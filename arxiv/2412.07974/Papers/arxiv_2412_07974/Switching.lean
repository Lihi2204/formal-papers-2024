module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, "Structure of non-trivial
   intersecting families", arXiv:2412.07974, https://arxiv.org/abs/2412.07974, DOI:
   https://doi.org/10.1090/proc/17238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07974.ShiftingShadow

/-!
# Three-Phase Bipartite Switching Engine and `ℋ_3` Comparison

This module formalizes the core three-phase bipartite switching argument of Section 3.1 of Andrey
Kupavskii, *Structure of non-trivial intersecting families* (`arXiv:2412.07974`), under standard
Lean axioms:

- **Core switching engine** (`switching_engine`): for `4 ≤ k`, `2 * k < n`, `3 ≤ t ≤ k - 1`,
  `#(avoid ℱ 0) ≤ (n - 4).choose (k - 3)`, and minimal common-intersection subfamily
  `ℳ ⊆ avoid ℱ 0` with `#(commonInter n ℳ) = t`, proves `#ℱ ≤ #(maxIntersectingWithAvoid n k ℳ)`
  with uniqueness for `5 ≤ k` and the `(ℰ_{n-4}, 𝒥_2)` dichotomy for `k = 4, t = 3`.
- **`ℋ_3` comparison** (`card_familyH_three_le_maxIntersectingWithAvoid`): immediate specialization
  of `switching_engine` to `familyH n k 3`, showing `#(familyH n k 3) ≤ #(ℱ')` with strict
  inequality for `5 ≤ k`.
-/

namespace Papers.arxiv_2412_07974

open Finset

/-! ### Private Helpers: Permutations, Projections, Rebuilding, and Switching Phases -/

private lemma exists_equiv_fix_and_map {n : ℕ} {P S₁ S₂ : Finset (Fin n)}
    (h1 : Disjoint P S₁) (h2 : Disjoint P S₂)
    (φ : {x : Fin n // x ∈ S₁} ≃ {y : Fin n // y ∈ S₂}) :
    ∃ e : Fin n ≃ Fin n, (∀ x ∈ P, e x = x) ∧
      (∀ x (hx : x ∈ S₁), e x = (φ ⟨x, hx⟩).1) ∧ S₁.map e.toEmbedding = S₂ := by
  let ψ : {x : Fin n // x ∈ P ∪ S₁} ≃ {y : Fin n // y ∈ P ∪ S₂} :=
    { toFun := fun ⟨x, hx⟩ ↦ if hP : x ∈ P then ⟨x, mem_union_left _ hP⟩
        else ⟨(φ ⟨x, (mem_union.mp hx).resolve_left hP⟩).1, mem_union_right _ (φ _).2⟩
      invFun := fun ⟨y, hy⟩ ↦ if hP : y ∈ P then ⟨y, mem_union_left _ hP⟩
        else ⟨(φ.symm ⟨y, (mem_union.mp hy).resolve_left hP⟩).1, mem_union_right _ (φ.symm _).2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by by_cases hP : x ∈ P <;> simp [hP, Finset.disjoint_right.mp h2]
      right_inv := fun ⟨y, hy⟩ ↦ by by_cases hP : y ∈ P <;> simp [hP, Finset.disjoint_right.mp h1] }
  have hS : ∀ x (hx : x ∈ S₁), ψ.extendSubtype x = (φ ⟨x, hx⟩).1 := fun x hx ↦ by
    simp [Equiv.extendSubtype_apply_of_mem, hx, Finset.disjoint_right.mp h1 hx, ψ]
  refine ⟨ψ.extendSubtype, fun x hx ↦ by simp [Equiv.extendSubtype_apply_of_mem, hx, ψ], hS, ?_⟩
  ext y; simp only [mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hS x hx ▸ (φ ⟨x, hx⟩).2,
    fun hy ↦ ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2, by simp [hS]⟩⟩

private lemma exists_equiv_fix_subset_map {n : ℕ} {P S₁ S₂ : Finset (Fin n)}
    (h1 : Disjoint P S₁) (h2 : Disjoint P S₂) (hcard : #S₁ = #S₂) :
    ∃ e : Fin n ≃ Fin n, (∀ x ∈ P, e x = x) ∧ S₁.map e.toEmbedding = S₂ :=
  let ⟨e, hfix, _, hmap⟩ := exists_equiv_fix_and_map h1 h2 (Fintype.equivOfCardEq (by simp [hcard]))
  ⟨e, hfix, hmap⟩

private lemma exists_equiv_normalize_commonInter {n k t : ℕ} (ht3 : 3 ≤ t) (htk : t ≤ k - 1)
    (h2k : 2 * k < n) {ℳ : Finset (Finset (Fin n))}
    (hℳ_av : ∀ M ∈ ℳ, (⟨0, by omega⟩ : Fin n) ∉ M) (hℳ_ci : #(commonInter n ℳ) = t) :
    ∃ e : Fin n ≃ Fin n, e ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      commonInter n (ℳ.map e.finsetCongr.toEmbedding) = finIcc n 2 (t + 1) := by
  have hn0 : 0 < n := by omega
  obtain ⟨M₀, hM₀⟩ := nonempty_of_card_commonInter_lt (ℳ := ℳ) (k := k) (by omega) (by omega)
  have h0_not : (⟨0, hn0⟩ : Fin n) ∉ commonInter n ℳ :=
    fun h0 ↦ hℳ_av M₀ hM₀ (mem_commonInter.mp h0 M₀ hM₀)
  obtain ⟨e, hfix, hmap⟩ := exists_equiv_fix_subset_map (P := {⟨0, hn0⟩}) (S₂ := finIcc n 2 (t + 1))
    (disjoint_singleton_left.mpr h0_not)
    (disjoint_singleton_left.mpr (zero_notMem_finIcc (by omega) hn0))
    (by rw [hℳ_ci, card_finIcc (by omega) (by omega) (by omega)]; omega)
  exact ⟨e, hfix ⟨0, hn0⟩ (mem_singleton_self _), by rw [commonInter_map_equiv, hmap]⟩

private lemma avoid_map_equiv_zero {n : ℕ} (hn : 0 < n) (e : Fin n ≃ Fin n)
    (he0 : e ⟨0, hn⟩ = ⟨0, hn⟩) (ℱ : Finset (Finset (Fin n))) :
    avoid (ℱ.map e.finsetCongr.toEmbedding) ⟨0, hn⟩ =
      (avoid ℱ ⟨0, hn⟩).map e.finsetCongr.toEmbedding := by
  ext A; simp only [mem_avoid, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨fun ⟨⟨B, hB, hEq⟩, h0⟩ ↦ ⟨B, ⟨hB, fun h0B ↦ h0 (hEq ▸ he0 ▸ mem_map_of_mem _ h0B)⟩, hEq⟩,
    fun ⟨B, ⟨hB, h0B⟩, hEq⟩ ↦ ⟨⟨B, hB, hEq⟩, fun h0 ↦ ?_⟩⟩
  obtain ⟨x, hxB, hxe⟩ := mem_map.mp (hEq ▸ h0)
  exact h0B (e.injective (hxe.trans he0.symm) ▸ hxB)

private lemma map_equiv_finIcc_eq_self {n a b : ℕ} (e : Fin n ≃ Fin n)
    (hfix : ∀ x ∈ finIcc n a b, e x = x) :
    (finIcc n a b).map e.toEmbedding = finIcc n a b := by
  ext y; simp only [mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨x, hx, h⟩ ↦ by rw [← h, hfix x hx]; exact hx, fun hy ↦ ⟨y, hy, hfix y hy⟩⟩

private lemma map_equiv_familyH_of_fix {n k u : ℕ} (hn : 0 < n) (e : Fin n ≃ Fin n)
    (hfix : ∀ x ∈ finIcc n 1 (u + 1), e x = x) :
    (familyH n k u).map e.finsetCongr.toEmbedding = familyH n k u := by
  have he0 : e ⟨0, hn⟩ = ⟨0, hn⟩ := hfix ⟨0, hn⟩ (by rw [mem_finIcc]; dsimp; omega)
  have hfixC : ∀ x ∈ finIcc n 2 (u + 1), e x = x :=
    fun x hx ↦ hfix x (finIcc_subset_finIcc (by omega) le_rfl hx)
  have hCmap := map_equiv_finIcc_eq_self e hfixC
  ext F; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, mem_familyH hn]
  refine ⟨fun ⟨A, ⟨hcard, h⟩, hEq⟩ ↦ ?_, fun ⟨hcard, h⟩ ↦
    ⟨F.map e.symm.toEmbedding, ⟨by rw [card_map]; exact hcard, ?_⟩, by ext y; simp⟩⟩
  · subst hEq
    refine ⟨by rw [card_map]; exact hcard, h.imp (fun hs ↦ hCmap ▸ map_subset_map.mpr hs)
      fun ⟨h0A, hhit⟩ ↦ ⟨he0 ▸ mem_map_of_mem _ h0A, fun hd ↦ hhit ?_⟩⟩
    rwa [← hCmap, disjoint_map] at hd
  · refine h.imp (fun hsub x hx ↦ mem_map.mpr ⟨x, hsub hx, e.symm_apply_eq.mpr (hfixC x hx).symm⟩)
      fun ⟨h0F, hhit⟩ ↦ ⟨mem_map.mpr ⟨⟨0, hn⟩, h0F, e.symm_apply_eq.mpr he0.symm⟩, fun hd ↦
        hhit (Finset.disjoint_left.mpr fun y hyF hyC ↦ Finset.disjoint_left.mp hd
          (mem_map.mpr ⟨y, hyF, e.symm_apply_eq.mpr (hfixC y hyC).symm⟩) hyC)⟩

private lemma sdiff_finIcc_subset_of_notMem {n i : ℕ} (hn : 0 < n) (hi2 : 2 ≤ i) (hin : i ≤ n)
    {B : Finset (Fin n)} (h0 : (⟨0, hn⟩ : Fin n) ∉ B) (hp : (⟨i - 1, by omega⟩ : Fin n) ∉ B) :
    B \ finIcc n 2 (i - 1) ⊆ finIcc n (i + 1) n := by
  intro x hx; obtain ⟨hxB, hxS⟩ := mem_sdiff.mp hx
  have hx0 : x.val ≠ 0 := fun h ↦ h0 ((show x = ⟨0, hn⟩ from Fin.ext h) ▸ hxB)
  have hxp : x.val ≠ i - 1 := fun h ↦ hp ((show x = ⟨i - 1, by omega⟩ from Fin.ext h) ▸ hxB)
  rw [mem_finIcc] at hxS ⊢; have := x.isLt; omega

private lemma mem_𝒫b_of_notMem {n k i : ℕ} (hn : 0 < n) (hi2 : 2 ≤ i) (hik : i ≤ k + 1)
    (hin : i ≤ n) {B : Finset (Fin n)} (hBcard : #B = k) (h0 : (⟨0, hn⟩ : Fin n) ∉ B)
    (hSB : finIcc n 2 (i - 1) ⊆ B) (hp : (⟨i - 1, by omega⟩ : Fin n) ∉ B) :
    B ∈ ((finIcc n (i + 1) n).powersetCard (k + 2 - i)).image (finIcc n 2 (i - 1) ∪ ·) :=
  mem_image.mpr ⟨B \ finIcc n 2 (i - 1), mem_powersetCard.mpr
    ⟨sdiff_finIcc_subset_of_notMem hn hi2 hin h0 hp, by
      rw [card_sdiff_of_subset hSB, hBcard, card_finIcc (by omega) (by omega) (by omega)]; omega⟩,
    union_sdiff_of_subset hSB⟩

private lemma image_union_subset_powersetCard_erase {n k r : ℕ} (hn : 0 < n)
    {P X : Finset (Fin n)} (hPX : Disjoint P X) (h0P : (⟨0, hn⟩ : Fin n) ∉ P)
    (h0X : (⟨0, hn⟩ : Fin n) ∉ X) (hcard : #P + r = k - 1) :
    (X.powersetCard r).image (P ∪ ·) ⊆ (Finset.univ.erase ⟨0, hn⟩).powersetCard (k - 1) := by
  intro Q hQ; obtain ⟨A, hA, rfl⟩ := mem_image.mp hQ
  obtain ⟨hAX, hAcard⟩ := mem_powersetCard.mp hA
  refine mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _, ?_⟩, ?_⟩
  · rw [mem_union, not_or]; exact ⟨h0P, fun h ↦ h0X (hAX h)⟩
  · rw [card_union_of_disjoint (hPX.mono_right hAX), hAcard, hcard]

private lemma maxIntersectingWithAvoid_four_two_iso_familyJ {n : ℕ} (hn : 8 < n)
    {ℳ : Finset (Finset (Fin n))} (hℳ_card : #ℳ = 2)
    (hℳ_sz : (ℳ : Set (Finset (Fin n))).Sized 4)
    (hℳ_av : ∀ M ∈ ℳ, (⟨0, by omega⟩ : Fin n) ∉ M)
    (hℳ_ci : commonInter n ℳ = finIcc n 2 4) :
    Finset.FamilyIsomorphic (maxIntersectingWithAvoid n 4 ℳ) (familyJ n 4 2) := by
  have hn0 : 0 < n := by omega
  obtain ⟨M₁, M₂, hMne, rfl⟩ := card_eq_two.mp hℳ_card
  set C := finIcc n 2 4
  have hCcard : #C = 3 := by rw [card_finIcc (by omega) (by omega) (by omega)]
  have mk_M : ∀ {M : Finset (Fin n)}, M ∈ ({M₁, M₂} : Finset _) →
      ∃ x, M \ C = {x} ∧ M = insert x C := fun {M} hM ↦ by
    have hsub : C ⊆ M := hℳ_ci ▸ commonInter_subset_of_mem hM
    obtain ⟨x, hx⟩ := card_eq_one.mp
      (show #(M \ C) = 1 by rw [card_sdiff_of_subset hsub, hℳ_sz hM, hCcard])
    exact ⟨x, hx, by rw [← union_sdiff_of_subset hsub, hx, union_comm, singleton_union]⟩
  obtain ⟨x₁, hx₁, hM₁⟩ := mk_M (mem_insert_self _ _)
  obtain ⟨x₂, hx₂, hM₂⟩ := mk_M (mem_insert_of_mem (mem_singleton_self _))
  have hxne : x₁ ≠ x₂ := fun h ↦ hMne (by rw [hM₁, hM₂, h])
  have hdisj₁ : Disjoint (finIcc n 1 4) ({x₁, x₂} : Finset (Fin n)) := by
    rw [Finset.disjoint_right]; intro x hx hxP
    have hms : x ∈ M₁ \ C ∨ x ∈ M₂ \ C := (mem_insert.mp hx).imp
      (fun h ↦ by rw [h, hx₁]; exact mem_singleton_self _)
      (fun h ↦ by rw [mem_singleton.mp h, hx₂]; exact mem_singleton_self _)
    have h0 : x ≠ ⟨0, hn0⟩ := fun h ↦ hms.elim
      (fun h1 ↦ hℳ_av M₁ (mem_insert_self _ _) (h ▸ (mem_sdiff.mp h1).1))
      (fun h2 ↦ hℳ_av M₂ (mem_insert_of_mem (mem_singleton_self _)) (h ▸ (mem_sdiff.mp h2).1))
    rw [mem_finIcc] at hxP; have hv : x.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    exact hms.elim (fun h ↦ (mem_sdiff.mp h).2) (fun h ↦ (mem_sdiff.mp h).2)
      (by rw [mem_finIcc]; omega)
  obtain ⟨e, hfix, hmap12⟩ := exists_equiv_fix_subset_map hdisj₁ (disjoint_finIcc_of_lt (by omega))
    (by rw [card_pair hxne, card_finIcc (by omega) (by omega) (by omega)] :
      #({x₁, x₂} : Finset (Fin n)) = #(finIcc n 5 6))
  have he0 : e ⟨0, hn0⟩ = ⟨0, hn0⟩ := hfix ⟨0, hn0⟩ (by rw [mem_finIcc]; dsimp; omega)
  have hCmap : C.map e.toEmbedding = C :=
    map_equiv_finIcc_eq_self e fun x hx ↦ hfix x (finIcc_subset_finIcc (by omega) le_rfl hx)
  have hℳ_map : ({M₁, M₂} : Finset (Finset (Fin n))).map e.finsetCongr.toEmbedding =
      familyEAvoid n 4 2 := by
    rw [familyEAvoid_def]; ext A
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, mem_insert,
      mem_singleton, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, rfl | rfl, rfl⟩
      · exact ⟨e x₁, hmap12 ▸ mem_map_of_mem _ (mem_insert_self _ _),
          by rw [hM₁, map_insert, hCmap]; rfl⟩
      · exact ⟨e x₂, hmap12 ▸ mem_map_of_mem _ (mem_insert_of_mem (mem_singleton_self _)), by
          rw [hM₂, map_insert, hCmap]; rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (hmap12 ▸ hy)
      rcases mem_insert.mp hx with rfl | hx2
      · exact ⟨M₁, Or.inl rfl, by rw [hM₁, map_insert, hCmap]⟩
      · exact ⟨M₂, Or.inr rfl, by rw [mem_singleton.mp hx2, hM₂, map_insert, hCmap]⟩
  exact (Finset.familyIsomorphic_iff.mpr ⟨e, by
    rw [← maxIntersectingWithAvoid_map_equiv hn0 e he0, hℳ_map, familyE_def]⟩).trans
    (familyE_two_iso_familyJ_two (by omega) (by omega))

private lemma union_injOn_powersetCard {α : Type*} [DecidableEq α] {P X : Finset α}
    (hPX : Disjoint P X) (r : ℕ) :
    Set.InjOn (P ∪ ·) ((X.powersetCard r : Finset (Finset α)) : Set (Finset α)) := by
  intro A₁ hA₁ A₂ hA₂ hEq
  simpa [union_sdiff_cancel_left (hPX.mono_right (mem_powersetCard.mp (mem_coe.mp hA₁)).1),
    union_sdiff_cancel_left (hPX.mono_right (mem_powersetCard.mp (mem_coe.mp hA₂)).1)] using
    congrArg (· \ P) hEq

private lemma bipartite_proj {n : ℕ} (hn : 0 < n) {ℋ : Finset (Finset (Fin n))}
    (hint : (ℋ : Set (Finset (Fin n))).Intersecting) {P S X : Finset (Fin n)} {a b : ℕ}
    (hPX : Disjoint P X) (hSX : Disjoint S X) (hPS : Disjoint P S) :
    let 𝒫_a := (X.powersetCard a).image (P ∪ ·); let 𝒫_b := (X.powersetCard b).image (S ∪ ·);
    let 𝒜 := (link ℋ ⟨0, hn⟩ ∩ 𝒫_a).image (· \ P);
    let ℬ := (avoid ℋ ⟨0, hn⟩ ∩ 𝒫_b).image (· \ S);
    #𝒫_a = (#X).choose a ∧ 𝒜 ⊆ X.powersetCard a ∧ ℬ ⊆ X.powersetCard b ∧
      #𝒜 = #(link ℋ ⟨0, hn⟩ ∩ 𝒫_a) ∧ #ℬ = #(avoid ℋ ⟨0, hn⟩ ∩ 𝒫_b) ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) ℬ := by
  intro 𝒫_a 𝒫_b 𝒜 ℬ
  have hinj : ∀ {R : Finset (Fin n)} {ℱ₀ 𝒬 : Finset (Finset (Fin n))},
      (∀ Q ∈ 𝒬, R ⊆ Q) → #((ℱ₀ ∩ 𝒬).image (· \ R)) = #(ℱ₀ ∩ 𝒬) := fun hsub ↦
    card_image_of_injOn fun Q₁ hQ₁ Q₂ hQ₂ hEq ↦ by
      rw [← union_sdiff_of_subset (hsub Q₁ (mem_inter.mp (mem_coe.mp hQ₁)).2),
        ← union_sdiff_of_subset (hsub Q₂ (mem_inter.mp (mem_coe.mp hQ₂)).2), hEq]
  refine ⟨by rw [card_image_of_injOn (union_injOn_powersetCard hPX a), card_powersetCard],
    fun A hA ↦ by
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hA
      obtain ⟨A', hA', rfl⟩ := mem_image.mp (mem_inter.mp hQ).2
      rwa [union_sdiff_cancel_left (hPX.mono_right (mem_powersetCard.mp hA').1)],
    fun B hB ↦ by
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hB
      obtain ⟨B', hB', rfl⟩ := mem_image.mp (mem_inter.mp hQ).2
      rwa [union_sdiff_cancel_left (hSX.mono_right (mem_powersetCard.mp hB').1)],
    hinj fun Q hQ ↦ by obtain ⟨_, _, rfl⟩ := mem_image.mp hQ; exact subset_union_left,
    hinj fun Q hQ ↦ by obtain ⟨_, _, rfl⟩ := mem_image.mp hQ; exact subset_union_left,
    fun A hA B hB hdisj ↦ ?_⟩
  obtain ⟨Q₁, hQ₁, rfl⟩ := mem_image.mp (mem_coe.mp hA)
  obtain ⟨Q₂, hQ₂, rfl⟩ := mem_image.mp (mem_coe.mp hB)
  obtain ⟨hQ₁lk, hQ₁pa⟩ := mem_inter.mp hQ₁; obtain ⟨hQ₂av, hQ₂pb⟩ := mem_inter.mp hQ₂
  obtain ⟨A', hA', rfl⟩ := mem_image.mp hQ₁pa; obtain ⟨B', hB', rfl⟩ := mem_image.mp hQ₂pb
  rw [union_sdiff_cancel_left (hPX.mono_right (mem_powersetCard.mp hA').1),
    union_sdiff_cancel_left (hSX.mono_right (mem_powersetCard.mp hB').1)] at hdisj
  apply crossIntersecting_link_avoid hint ⟨0, hn⟩ hQ₁lk hQ₂av
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨hPS, hPX.mono_right (mem_powersetCard.mp hB').1⟩,
    hSX.symm.mono_left (mem_powersetCard.mp hA').1, hdisj⟩

private def rebuildFamily {n : ℕ} (hn : 0 < n)
    (𝒜_link ℬ_av : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ℬ_av ∪ 𝒜_link.image (insert ⟨0, hn⟩)

private lemma rebuildFamily_props {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {𝒜_link ℬ_av : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜_link ⊆ (Finset.univ.erase ⟨0, hn⟩).powersetCard (k - 1))
    (hℬ : ℬ_av ⊆ (Finset.univ.erase ⟨0, hn⟩).powersetCard k)
    (hℬ_int : (ℬ_av : Set (Finset (Fin n))).Intersecting)
    (hcross : Set.CrossIntersecting (𝒜_link : Set (Finset (Fin n))) ℬ_av) :
    let ℋ' := rebuildFamily hn 𝒜_link ℬ_av;
    avoid ℋ' ⟨0, hn⟩ = ℬ_av ∧ link ℋ' ⟨0, hn⟩ = 𝒜_link ∧
      (ℋ' : Set (Finset (Fin n))).Sized k ∧ (ℋ' : Set (Finset (Fin n))).Intersecting ∧
      #ℋ' = #𝒜_link + #ℬ_av := by
  intro ℋ'
  have h0A : ∀ A ∈ 𝒜_link, (⟨0, hn⟩ : Fin n) ∉ A :=
    fun A hA ↦ (subset_erase.mp (mem_powersetCard.mp (h𝒜 hA)).1).2
  have h0B : ∀ B ∈ ℬ_av, (⟨0, hn⟩ : Fin n) ∉ B :=
    fun B hB ↦ (subset_erase.mp (mem_powersetCard.mp (hℬ hB)).1).2
  have hav : avoid ℋ' ⟨0, hn⟩ = ℬ_av := by
    ext F; simp only [ℋ', rebuildFamily, mem_avoid, mem_union, mem_image]
    exact ⟨fun ⟨h, h0F⟩ ↦ h.elim id fun ⟨_, _, hEq⟩ ↦ (h0F (hEq ▸ mem_insert_self _ _)).elim,
      fun hB ↦ ⟨Or.inl hB, h0B F hB⟩⟩
  have hlk : link ℋ' ⟨0, hn⟩ = 𝒜_link := by
    ext A; simp only [ℋ', rebuildFamily, mem_link, mem_union, mem_image]
    refine ⟨fun ⟨h0, h⟩ ↦ h.elim (fun hB ↦ (h0B _ hB (mem_insert_self _ _)).elim)
      fun ⟨A', hA', hEq⟩ ↦ ?_, fun hA ↦ ⟨h0A A hA, Or.inr ⟨A, hA, rfl⟩⟩⟩
    have : A' = A := by
      simpa [erase_insert (h0A A' hA'), erase_insert h0] using congrArg (·.erase ⟨0, hn⟩) hEq
    exact this ▸ hA'
  refine ⟨hav, hlk, fun F hF ↦ ?_, fun F₁ hF₁ F₂ hF₂ hdisj ↦ ?_,
    by rw [← card_avoid_add_card_link ℋ' ⟨0, hn⟩, hav, hlk, add_comm]⟩
  · rcases mem_union.mp (mem_coe.mp hF) with hB | hA
    · exact (mem_powersetCard.mp (hℬ hB)).2
    · obtain ⟨A, hA', rfl⟩ := mem_image.mp hA
      rw [card_insert_of_notMem (h0A A hA'), (mem_powersetCard.mp (h𝒜 hA')).2]; omega
  · rcases mem_union.mp (mem_coe.mp hF₁) with hB₁ | hA₁ <;>
      rcases mem_union.mp (mem_coe.mp hF₂) with hB₂ | hA₂
    · exact hℬ_int hB₁ hB₂ hdisj
    · obtain ⟨A₂, hA₂', rfl⟩ := mem_image.mp hA₂
      exact hcross hA₂' hB₁ (disjoint_insert_right.mp hdisj).2.symm
    · obtain ⟨A₁, hA₁', rfl⟩ := mem_image.mp hA₁
      exact hcross hA₁' hB₂ (disjoint_insert_left.mp hdisj).2
    · obtain ⟨_, _, rfl⟩ := mem_image.mp hA₁; obtain ⟨_, _, rfl⟩ := mem_image.mp hA₂
      exact Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (mem_insert_self _ _)

private lemma switch_step {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {ℋ 𝒫_a 𝒜_new ℬ_rem : Finset (Finset (Fin n))}
    (hsz : (ℋ : Set (Finset (Fin n))).Sized k) (hint : (ℋ : Set (Finset (Fin n))).Intersecting)
    (h𝒫a : 𝒫_a ⊆ (Finset.univ.erase ⟨0, hn⟩).powersetCard (k - 1))
    (h𝒜new : 𝒜_new ⊆ 𝒫_a) (hℬrem : ℬ_rem ⊆ avoid ℋ ⟨0, hn⟩)
    (hcross : Set.CrossIntersecting (𝒜_new : Set (Finset (Fin n)))
      ((avoid ℋ ⟨0, hn⟩ \ ℬ_rem : Finset (Finset (Fin n))) : Set (Finset (Fin n))))
    (hle : #(link ℋ ⟨0, hn⟩ ∩ 𝒫_a) + #ℬ_rem ≤ #𝒜_new) :
    ∃ ℋ' : Finset (Finset (Fin n)), avoid ℋ' ⟨0, hn⟩ = avoid ℋ ⟨0, hn⟩ \ ℬ_rem ∧
      (ℋ' : Set (Finset (Fin n))).Sized k ∧ (ℋ' : Set (Finset (Fin n))).Intersecting ∧
      #ℋ ≤ #ℋ' ∧ (#(link ℋ ⟨0, hn⟩ ∩ 𝒫_a) + #ℬ_rem < #𝒜_new → #ℋ < #ℋ') := by
  set 𝒜_link := (link ℋ ⟨0, hn⟩ \ 𝒫_a) ∪ 𝒜_new; set ℬ_av := avoid ℋ ⟨0, hn⟩ \ ℬ_rem
  obtain ⟨hav, _, hsz', hint', hcard'⟩ := rebuildFamily_props hn hk
    (union_subset (sdiff_subset.trans (link_subset_powersetCard_erase hsz ⟨0, hn⟩))
      (h𝒜new.trans h𝒫a))
    (sdiff_subset.trans (avoid_subset_powersetCard_erase hsz ⟨0, hn⟩))
    (fun _ hA _ hB ↦ intersecting_avoid hint ⟨0, hn⟩ (mem_sdiff.mp hA).1 (mem_sdiff.mp hB).1)
    fun A hA B hB ↦ (mem_union.mp (mem_coe.mp hA)).elim
      (fun hAold ↦ crossIntersecting_link_avoid hint ⟨0, hn⟩
        (mem_sdiff.mp hAold).1 (mem_sdiff.mp hB).1)
      (fun hAnew ↦ hcross hAnew hB)
  have hAcard : #(link ℋ ⟨0, hn⟩ \ 𝒫_a ∪ 𝒜_new) = #(link ℋ ⟨0, hn⟩ \ 𝒫_a) + #𝒜_new :=
    card_union_of_disjoint (disjoint_sdiff_self_left.mono_right h𝒜new)
  have hLsplit : #(link ℋ ⟨0, hn⟩ \ 𝒫_a) + #(link ℋ ⟨0, hn⟩ ∩ 𝒫_a) = #(link ℋ ⟨0, hn⟩) :=
    card_sdiff_add_card_inter (link ℋ ⟨0, hn⟩) 𝒫_a
  have hBsplit : #(avoid ℋ ⟨0, hn⟩ \ ℬ_rem) + #ℬ_rem = #(avoid ℋ ⟨0, hn⟩) := by
    rw [card_sdiff_of_subset hℬrem]; exact Nat.sub_add_cancel (card_le_card hℬrem)
  have hHsum := card_avoid_add_card_link ℋ ⟨0, hn⟩
  refine ⟨rebuildFamily hn 𝒜_link ℬ_av, hav, hsz', hint', ?_, fun hlt ↦ ?_⟩
  · rw [hcard', hAcard]; omega
  · rw [hcard', hAcard]; omega

private lemma phase1_switching {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n) (ht3 : 3 ≤ t)
    (htk : t ≤ k - 1) {𝒢 ℳ : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized k) (hint : (𝒢 : Set (Finset (Fin n))).Intersecting)
    (hsh : IsShiftedOnPrefix n t 𝒢)
    (hav_le : #(avoid 𝒢 ⟨0, by omega⟩) ≤ (n - 4).choose (k - 3))
    (hℳ_sub : ℳ ⊆ avoid 𝒢 ⟨0, by omega⟩) (hℳ_ci : ∀ M ∈ ℳ, finIcc n 2 (t + 1) ⊆ M) :
    ∃ ℋ : Finset (Finset (Fin n)),
      avoid ℋ ⟨0, by omega⟩ ⊆ avoid 𝒢 ⟨0, by omega⟩ ∧ ℳ ⊆ avoid ℋ ⟨0, by omega⟩ ∧
      (ℋ : Set (Finset (Fin n))).Sized k ∧ (ℋ : Set (Finset (Fin n))).Intersecting ∧
      (∀ B ∈ avoid ℋ ⟨0, by omega⟩, finIcc n 2 (t + 1) ⊆ B) ∧
      #𝒢 ≤ #ℋ ∧ (avoid ℋ ⟨0, by omega⟩ ≠ avoid 𝒢 ⟨0, by omega⟩ → #𝒢 < #ℋ) := by
  have hn0 : 0 < n := by omega
  suffices h : ∀ r : ℕ, r ≤ t → ∃ ℋ : Finset (Finset (Fin n)),
      avoid ℋ ⟨0, hn0⟩ ⊆ avoid 𝒢 ⟨0, hn0⟩ ∧ ℳ ⊆ avoid ℋ ⟨0, hn0⟩ ∧
      (ℋ : Set (Finset (Fin n))).Sized k ∧ (ℋ : Set (Finset (Fin n))).Intersecting ∧
      (∀ B ∈ avoid ℋ ⟨0, hn0⟩, finIcc n 2 (r + 1) ⊆ B) ∧
      #𝒢 ≤ #ℋ ∧ (avoid ℋ ⟨0, hn0⟩ ≠ avoid 𝒢 ⟨0, hn0⟩ → #𝒢 < #ℋ) from h t le_rfl
  intro r; induction r with
  | zero =>
    intro _; exact ⟨𝒢, Subset.rfl, hℳ_sub, hsz, hint, fun _ _ ↦ by
      rw [finIcc_eq_empty_of_gt (by omega)]; exact empty_subset _, le_rfl, fun h ↦ (h rfl).elim⟩
  | succ r ih =>
    intro hrt; obtain ⟨ℋ, hav_sub, hℳH, hszH, hintH, hpref, hle, hstrict⟩ := ih (by omega)
    clear ih; set i : ℕ := r + 2; let p : Fin n := ⟨i - 1, by omega⟩
    set S := finIcc n 2 (i - 1); set X := finIcc n (i + 1) n
    have hXcard : #X = n - i := by rw [card_finIcc (by omega) (by omega) le_rfl]; omega
    have hp_notX : p ∉ X := by rw [mem_finIcc]; dsimp [p]; omega
    have hp_notS : p ∉ S := by rw [mem_finIcc]; dsimp [p]; omega
    have hdisjSX : Disjoint S X := disjoint_finIcc_of_lt (by omega)
    set 𝒫_a := (X.powersetCard (k - 2)).image ({p} ∪ ·)
    set 𝒫_b := (X.powersetCard (k + 2 - i)).image (S ∪ ·)
    set 𝒜 := (link ℋ ⟨0, hn0⟩ ∩ 𝒫_a).image (· \ {p})
    set ℬ := (avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).image (· \ S)
    obtain ⟨h𝒫a_card, h𝒜_sub, hℬ_sub, h𝒜_card, hℬ_card, hcrossAB⟩ :=
      bipartite_proj (a := k - 2) (b := k + 2 - i) hn0 hintH (disjoint_singleton_left.mpr hp_notX)
        hdisjSX (disjoint_singleton_left.mpr hp_notS)
    have h𝒫a_sub : 𝒫_a ⊆ (Finset.univ.erase ⟨0, hn0⟩).powersetCard (k - 1) :=
      image_union_subset_powersetCard_erase hn0 (disjoint_singleton_left.mpr hp_notX)
        (fun h ↦ by have := congrArg Fin.val (mem_singleton.mp h); dsimp [p] at this; omega)
        (zero_notMem_finIcc (by omega) hn0) (by rw [card_singleton]; omega)
    have hℬ_hi : k - 2 ≤ k + 2 - i → #ℬ ≤ (#X - (k + 2 - i) - 1 + (k - 2)).choose (k - 2 - 1) := by
      intro _; rw [show #X - (k + 2 - i) - 1 + (k - 2) = n - 5 by omega,
        show k - 2 - 1 = k - 3 by omega]
      refine (card_le_card fun B hB ↦ ?_).trans
        (prop_slice_card_le (i := i) hk h2k ht3 (by omega) (by omega) hsz hsh hav_le)
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hB
      obtain ⟨hQav, hQpb⟩ := mem_inter.mp hQ; obtain ⟨B', hB', rfl⟩ := mem_image.mp hQpb
      rw [union_sdiff_cancel_left (hdisjSX.mono_right (mem_powersetCard.mp hB').1), mem_slice]
      exact ⟨(mem_powersetCard.mp hB').1, by rw [union_comm]; exact hav_sub hQav⟩
    have hci := cor_crossIntersecting_le (Y := X) (a := k - 2) (b := k + 2 - i)
      (by omega) (by omega) (by omega) h𝒜_sub hℬ_sub hcrossAB hℬ_hi
    have hnew_pref : ∀ B ∈ avoid ℋ ⟨0, hn0⟩ \ (avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b), finIcc n 2 i ⊆ B := by
      intro B hB; obtain ⟨hBav, hBnot⟩ := mem_sdiff.mp hB; have hSB := hpref B hBav
      have hpB : p ∈ B := by
        by_contra hpnot
        exact hBnot (mem_inter.mpr ⟨hBav, mem_𝒫b_of_notMem hn0 (by omega) (by omega) (by omega)
          (hszH (mem_avoid.mp hBav).1) (mem_avoid.mp hBav).2 hSB hpnot⟩)
      have hSu : insert p S = finIcc n 2 i := by
        have h := finIcc_insert_succ (n := n) (a := 2) (b := i - 1) (by omega) (by omega)
        simpa [i, p, S, show i - 1 + 1 = i by omega] using h
      rw [← hSu]; exact insert_subset hpB hSB
    obtain ⟨ℋ', hav', hsz', hint', hle', hlt'⟩ := switch_step hn0 (by omega) hszH hintH
      h𝒫a_sub Subset.rfl inter_subset_left
      (fun Q hQ B hB hd ↦ by
        obtain ⟨A, _, rfl⟩ := mem_image.mp (mem_coe.mp hQ)
        exact Finset.disjoint_left.mp hd (mem_union_left A (mem_singleton_self p))
          (hnew_pref B hB (by rw [mem_finIcc]; dsimp [p]; omega)))
      (by rw [← h𝒜_card, ← hℬ_card, h𝒫a_card]; exact hci.1)
    have hℳH' : ℳ ⊆ avoid ℋ' ⟨0, hn0⟩ := by
      rw [hav']; intro M hM; refine mem_sdiff.mpr ⟨hℳH hM, fun hMpb ↦ ?_⟩
      obtain ⟨B, hB, hMeq⟩ := mem_image.mp (mem_inter.mp hMpb).2
      have hpM : p ∈ S ∪ B := hMeq ▸ hℳ_ci M hM (by rw [mem_finIcc]; dsimp [p]; omega)
      exact (mem_union.mp hpM).elim hp_notS fun hpB ↦ hp_notX ((mem_powersetCard.mp hB).1 hpB)
    refine ⟨ℋ', hav' ▸ sdiff_subset.trans hav_sub, hℳH', hsz', hint',
      fun B hB ↦ hnew_pref B (hav' ▸ hB), hle.trans hle', fun hne ↦ ?_⟩
    by_cases hBne : (avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).Nonempty
    · exact lt_of_le_of_lt hle
        (hlt' (by rw [← h𝒜_card, ← hℬ_card, h𝒫a_card]; exact hci.2 (hBne.image _)))
    · rw [not_nonempty_iff_eq_empty] at hBne; rw [hav', hBne, sdiff_empty] at hne
      exact lt_of_lt_of_le (hstrict hne) hle'

private lemma phase2_step {n k : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n) {i : ℕ}
    (hi5 : 5 ≤ i) (hik : i ≤ k + 1) {ℋ : Finset (Finset (Fin n))} {M_r : Finset (Fin n)}
    (hsz : (ℋ : Set (Finset (Fin n))).Sized k) (hint : (ℋ : Set (Finset (Fin n))).Intersecting)
    (hMr_av : M_r ∈ avoid ℋ ⟨0, by omega⟩) (hMr_pref : finIcc n 2 (i - 1) ⊆ M_r)
    (hMr_not : (⟨i - 1, by omega⟩ : Fin n) ∉ M_r)
    (hother : ∀ B ∈ avoid ℋ ⟨0, by omega⟩,
      B ≠ M_r → ¬ (finIcc n 2 (i - 1) ⊆ B) → (⟨i - 1, by omega⟩ : Fin n) ∈ B) :
    let 𝒫_b := ((finIcc n (i + 1) n).powersetCard (k + 2 - i)).image (finIcc n 2 (i - 1) ∪ ·);
    ∃ ℋ' : Finset (Finset (Fin n)),
      avoid ℋ' ⟨0, by omega⟩ = avoid ℋ ⟨0, by omega⟩ \ ((avoid ℋ ⟨0, by omega⟩ ∩ 𝒫_b).erase M_r) ∧
      (ℋ' : Set (Finset (Fin n))).Sized k ∧ (ℋ' : Set (Finset (Fin n))).Intersecting ∧
      #ℋ ≤ #ℋ' ∧ (1 < #(avoid ℋ ⟨0, by omega⟩ ∩ 𝒫_b) →
        ¬ (k = 4 ∧ i = 5 ∧ #(avoid ℋ ⟨0, by omega⟩ ∩ 𝒫_b) = n - 5) → #ℋ < #ℋ') := by
  have hn0 : 0 < n := by omega
  let p : Fin n := ⟨i - 1, by omega⟩
  set S := finIcc n 2 (i - 1); set X := finIcc n (i + 1) n; set b : ℕ := k + 2 - i
  have hXcard : #X = n - i := by rw [card_finIcc (by omega) (by omega) le_rfl]; omega
  have hScard : #S = i - 2 := by rw [card_finIcc (by omega) (by omega) (by omega)]; omega
  have hp_notX : p ∉ X := by rw [mem_finIcc]; dsimp [p]; omega
  have hp_notS : p ∉ S := by rw [mem_finIcc]; dsimp [p]; omega
  have hdisjSX : Disjoint S X := disjoint_finIcc_of_lt (by omega)
  set 𝒫_a := (X.powersetCard (k - 2)).image ({p} ∪ ·); set 𝒫_b := (X.powersetCard b).image (S ∪ ·)
  set 𝒜 := (link ℋ ⟨0, hn0⟩ ∩ 𝒫_a).image (· \ {p}); set ℬ := (avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).image (· \ S)
  obtain ⟨_, h𝒜_sub, hℬ_sub, h𝒜_card, hℬ_card, hcrossAB⟩ :=
    bipartite_proj (a := k - 2) (b := b) hn0 hint (disjoint_singleton_left.mpr hp_notX) hdisjSX
      (disjoint_singleton_left.mpr hp_notS)
  have h𝒫a_sub : 𝒫_a ⊆ (Finset.univ.erase ⟨0, hn0⟩).powersetCard (k - 1) :=
    image_union_subset_powersetCard_erase hn0 (disjoint_singleton_left.mpr hp_notX)
      (fun h ↦ by have := congrArg Fin.val (mem_singleton.mp h); dsimp [p] at this; omega)
      (zero_notMem_finIcc (by omega) hn0) (by rw [card_singleton]; omega)
  have hMr_sdiff_sub : M_r \ S ⊆ X :=
    sdiff_finIcc_subset_of_notMem hn0 (by omega) (by omega) (mem_avoid.mp hMr_av).2 hMr_not
  have hMr_sdiff_card : #(M_r \ S) = b := by
    rw [card_sdiff_of_subset hMr_pref, hsz (mem_avoid.mp hMr_av).1, hScard]; omega
  have hMr_pb : M_r ∈ avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b := mem_inter.mpr ⟨hMr_av,
    mem_𝒫b_of_notMem hn0 (by omega) hik (by omega) (hsz (mem_avoid.mp hMr_av).1)
      (mem_avoid.mp hMr_av).2 hMr_pref hMr_not⟩
  have hℬ_lo : (#X - b).choose (b - b) ≤ #ℬ := by
    rw [Nat.sub_self, Nat.choose_zero_right, hℬ_card]; exact card_pos.mpr ⟨M_r, hMr_pb⟩
  have hsub_add := cor_crossIntersecting_sub_add (a := k - 2) (b := b) (j := b)
    (by omega) (by omega) (by omega) (by omega) le_rfl h𝒜_sub hℬ_sub hcrossAB hℬ_lo
  rw [Nat.sub_self, Nat.choose_zero_right] at hsub_add
  set 𝒜'_new := ((X.powersetCard (k - 2)).filter fun A ↦ ¬ Disjoint A (M_r \ S)).image ({p} ∪ ·)
  have h𝒜'_card : #𝒜'_new = (#X).choose (k - 2) - (#X - b).choose (k - 2) := by
    rw [card_image_of_injOn ((union_injOn_powersetCard
      (disjoint_singleton_left.mpr hp_notX) (k - 2)).mono (filter_subset _ _))]
    have hpart := card_filter_add_card_filter_not (s := X.powersetCard (k - 2))
      (fun A ↦ ¬ Disjoint A (M_r \ S))
    have hdisj_eq : (X.powersetCard (k - 2)).filter (fun A ↦ ¬ ¬ Disjoint A (M_r \ S)) =
        (X \ (M_r \ S)).powersetCard (k - 2) := by
      ext A; simp only [mem_filter, not_not, mem_powersetCard, subset_sdiff]; tauto
    rw [hdisj_eq, card_powersetCard, card_powersetCard, card_sdiff_of_subset hMr_sdiff_sub,
      hMr_sdiff_card] at hpart; omega
  have h𝒜_eq : #𝒜 = #(link ℋ ⟨0, hn0⟩ ∩ 𝒫_a) := h𝒜_card
  have hℬ_eq : #ℬ = #(avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b) := hℬ_card
  have hℬ_rem_card : #((avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).erase M_r) + 1 = #ℬ := by
    rw [hℬ_eq, card_erase_add_one hMr_pb]
  have hcross_new : Set.CrossIntersecting (𝒜'_new : Set (Finset (Fin n)))
      ((avoid ℋ ⟨0, hn0⟩ \ ((avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).erase M_r) : Finset _) : Set _) := by
    intro Q hQ B hB hdisj
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hQ)
    obtain ⟨hBav, hBnot⟩ := mem_sdiff.mp (mem_coe.mp hB)
    by_cases hBM : B = M_r
    · subst hBM
      exact (mem_filter.mp hA).2 ((disjoint_union_left.mp hdisj).2.mono_right sdiff_subset)
    · have hpB : p ∈ B := by
        by_cases hSB : S ⊆ B
        · by_contra hpnot; exact hBnot (mem_erase.mpr ⟨hBM, mem_inter.mpr ⟨hBav,
            mem_𝒫b_of_notMem hn0 (by omega) hik (by omega) (hsz (mem_avoid.mp hBav).1)
              (mem_avoid.mp hBav).2 hSB hpnot⟩⟩)
        · exact hother B hBav hBM hSB
      exact Finset.disjoint_left.mp hdisj (mem_union_left A (mem_singleton_self p)) hpB
  have hle_sw : #(link ℋ ⟨0, hn0⟩ ∩ 𝒫_a) + #((avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).erase M_r) ≤ #𝒜'_new := by
    have h1 : #𝒜 + #ℬ ≤ #𝒜'_new + 1 := by rw [h𝒜'_card]; exact hsub_add.1
    rw [← h𝒜_eq]; omega
  obtain ⟨ℋ', hav', hsz', hint', hle', hlt'⟩ := switch_step hn0 (by omega) hsz hint h𝒫a_sub
    (image_subset_image (filter_subset _ _)) ((erase_subset _ _).trans inter_subset_left)
    hcross_new hle_sw
  refine ⟨ℋ', hav', hsz', hint', hle', fun hgt hnot ↦ hlt' ?_⟩
  have hlt_sa : #𝒜 + #ℬ < #𝒜'_new + 1 := by
    rw [h𝒜'_card]; apply hsub_add.2 (by rw [hℬ_eq]; exact hgt)
    rintro ⟨hba1, hb1, hBeq⟩; apply hnot; refine ⟨by omega, by omega, ?_⟩
    rw [← hℬ_eq, hBeq, hb1, Nat.choose_one_right, hXcard]; omega
  rw [h𝒜_eq, ← hℬ_rem_card, ← Nat.add_assoc] at hlt_sa
  exact Nat.lt_of_add_lt_add_right hlt_sa

private lemma phase2_switching_ge_five {n k t z : ℕ} (hk : 5 ≤ k) (h2k : 2 * k < n)
    (ht3 : 3 ≤ t) (_htk : t ≤ k - 1) (hz2 : 2 ≤ z) (hz_le : z ≤ k - t + 1)
    {ℋ₁ ℳ : Finset (Finset (Fin n))} (M : Fin z → Finset (Fin n))
    (hM_mem : ∀ l : Fin z, M l ∈ ℳ) (hM_surj : ∀ X ∈ ℳ, ∃ l : Fin z, M l = X)
    (hM_not : ∀ l : Fin z, (⟨t + 1 + l.val, by omega⟩ : Fin n) ∉ M l)
    (hM_other : ∀ l l' : Fin z, l' ≠ l → (⟨t + 1 + l.val, by omega⟩ : Fin n) ∈ M l')
    (hsz : (ℋ₁ : Set (Finset (Fin n))).Sized k) (hint : (ℋ₁ : Set (Finset (Fin n))).Intersecting)
    (hℳ_sub : ℳ ⊆ avoid ℋ₁ ⟨0, by omega⟩)
    (hpref : ∀ B ∈ avoid ℋ₁ ⟨0, by omega⟩, finIcc n 2 (t + 1) ⊆ B) :
    ∃ ℋ₂ : Finset (Finset (Fin n)),
      avoid ℋ₂ ⟨0, by omega⟩ ⊆ avoid ℋ₁ ⟨0, by omega⟩ ∧ ℳ ⊆ avoid ℋ₂ ⟨0, by omega⟩ ∧
      (ℋ₂ : Set (Finset (Fin n))).Sized k ∧ (ℋ₂ : Set (Finset (Fin n))).Intersecting ∧
      (∀ B ∈ avoid ℋ₂ ⟨0, by omega⟩, B ∉ ℳ → finIcc n 2 (t + z + 1) ⊆ B) ∧
      #ℋ₁ ≤ #ℋ₂ ∧ (avoid ℋ₂ ⟨0, by omega⟩ ≠ avoid ℋ₁ ⟨0, by omega⟩ → #ℋ₁ < #ℋ₂) := by
  have hn0 : 0 < n := by omega
  suffices h : ∀ r : ℕ, r ≤ z → ∃ ℋ : Finset (Finset (Fin n)),
      avoid ℋ ⟨0, hn0⟩ ⊆ avoid ℋ₁ ⟨0, hn0⟩ ∧ ℳ ⊆ avoid ℋ ⟨0, hn0⟩ ∧
      (ℋ : Set (Finset (Fin n))).Sized k ∧ (ℋ : Set (Finset (Fin n))).Intersecting ∧
      (∀ B ∈ avoid ℋ ⟨0, hn0⟩, (∀ l : Fin z, l.val < r → B ≠ M l) → finIcc n 2 (t + 1 + r) ⊆ B) ∧
      #ℋ₁ ≤ #ℋ ∧ (avoid ℋ ⟨0, hn0⟩ ≠ avoid ℋ₁ ⟨0, hn0⟩ → #ℋ₁ < #ℋ) by
    obtain ⟨ℋ₂, hsub, hℳ2, hsz2, hint2, hp2, hle2, hst2⟩ := h z le_rfl
    exact ⟨ℋ₂, hsub, hℳ2, hsz2, hint2, fun B hB hnot ↦ by
      rw [show t + z + 1 = t + 1 + z by omega]
      exact hp2 B hB fun l _ hEq ↦ hnot (hEq ▸ hM_mem l), hle2, hst2⟩
  intro r; induction r with
  | zero =>
    intro _; exact ⟨ℋ₁, Subset.rfl, hℳ_sub, hsz, hint, fun B hB _ ↦ hpref B hB,
      le_rfl, fun h ↦ (h rfl).elim⟩
  | succ r ih =>
    intro hrz; obtain ⟨ℋ, hav_sub, hℳH, hszH, hintH, hprefH, hle, hstrict⟩ := ih (by omega)
    clear ih; let rFin : Fin z := ⟨r, by omega⟩; set i : ℕ := t + 2 + r
    have hMr_pref : finIcc n 2 (i - 1) ⊆ M rFin := fun x hx ↦ by
      rw [mem_finIcc] at hx
      by_cases hxt : x.val + 1 ≤ t + 1
      · exact hpref (M rFin) (hℳ_sub (hM_mem rFin)) (by rw [mem_finIcc]; omega)
      · let l' : Fin z := ⟨x.val - (t + 1), by omega⟩
        have hne : rFin ≠ l' := fun h ↦ by
          have := congrArg Fin.val h; dsimp [rFin, l'] at this; omega
        have hx_lt : t + 1 + l'.val < n := by dsimp [l']; omega
        exact (show x = ⟨t + 1 + l'.val, hx_lt⟩ from Fin.ext (by dsimp [l']; omega)) ▸
          hM_other l' rFin hne
    by_cases hik : i ≤ k + 1
    · have hother : ∀ B ∈ avoid ℋ ⟨0, hn0⟩,
          B ≠ M rFin → ¬ (finIcc n 2 (i - 1) ⊆ B) → (⟨i - 1, by omega⟩ : Fin n) ∈ B := by
        intro B hB _ hnot
        have hex : ∃ l : Fin z, l.val < r ∧ B = M l := by
          by_contra hall; push Not at hall; exact hnot (by simpa [i] using hprefH B hB hall)
        obtain ⟨l, hlr, rfl⟩ := hex
        simpa [i, rFin] using hM_other rFin l fun h ↦ by
          have := congrArg Fin.val h; dsimp [rFin] at this; omega
      have hMr_not' : (⟨i - 1, by omega⟩ : Fin n) ∉ M rFin := by simpa [i, rFin] using hM_not rFin
      obtain ⟨ℋ', hav', hsz', hint', hle', hlt'⟩ := phase2_step (by omega) h2k (i := i)
        (by omega) hik hszH hintH (hℳH (hM_mem rFin)) hMr_pref hMr_not' hother
      set 𝒫_b := ((finIcc n (i + 1) n).powersetCard (k + 2 - i)).image (finIcc n 2 (i - 1) ∪ ·)
      have hℳH' : ℳ ⊆ avoid ℋ' ⟨0, hn0⟩ := by
        rw [hav']; intro X hX; refine mem_sdiff.mpr ⟨hℳH hX, fun hXer ↦ ?_⟩
        obtain ⟨hXne, hXinter⟩ := mem_erase.mp hXer; obtain ⟨l, rfl⟩ := hM_surj X hX
        have hp_in : (⟨i - 1, by omega⟩ : Fin n) ∈ M l := by
          simpa [i, rFin] using hM_other rFin l (fun h ↦ hXne (congrArg M h))
        obtain ⟨B, hB, hMeq⟩ := mem_image.mp (mem_inter.mp hXinter).2
        rcases mem_union.mp (hMeq ▸ hp_in) with h1 | h2
        · rw [mem_finIcc] at h1; dsimp at h1; omega
        · have := (mem_powersetCard.mp hB).1 h2; rw [mem_finIcc] at this; dsimp at this; omega
      have hprefH' : ∀ B ∈ avoid ℋ' ⟨0, hn0⟩,
          (∀ l : Fin z, l.val < r + 1 → B ≠ M l) → finIcc n 2 (t + 1 + (r + 1)) ⊆ B := by
        intro B hB hBnot; obtain ⟨hBav, hBnot_er⟩ := mem_sdiff.mp (hav' ▸ hB)
        have hSB : finIcc n 2 (i - 1) ⊆ B := by
          simpa [i] using hprefH B hBav fun l hl ↦ hBnot l (by omega)
        have hpB : (⟨i - 1, by omega⟩ : Fin n) ∈ B := by
          by_contra hpnot
          exact hBnot_er (mem_erase.mpr ⟨hBnot rFin (by dsimp [rFin]; omega), mem_inter.mpr ⟨hBav,
            mem_𝒫b_of_notMem hn0 (by omega) hik (by omega) (hszH (mem_avoid.mp hBav).1)
              (mem_avoid.mp hBav).2 hSB hpnot⟩⟩)
        have hSu : insert (⟨i - 1, by omega⟩ : Fin n) (finIcc n 2 (i - 1)) =
            finIcc n 2 (t + 1 + (r + 1)) := by
          rw [show t + 1 + (r + 1) = (i - 1) + 1 by omega]
          exact finIcc_insert_succ (n := n) (a := 2) (b := i - 1) (by omega) (by omega)
        rw [← hSu]; exact insert_subset hpB hSB
      refine ⟨ℋ', hav' ▸ sdiff_subset.trans hav_sub, hℳH', hsz', hint', hprefH',
        hle.trans hle', fun hne ↦ ?_⟩
      by_cases hgt1 : 1 < #(avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b)
      · exact lt_of_le_of_lt hle (hlt' hgt1 fun h ↦ by omega)
      · have hMr_in : M rFin ∈ avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b := mem_inter.mpr ⟨hℳH (hM_mem rFin),
          mem_𝒫b_of_notMem hn0 (by omega) hik (by omega) (hszH (mem_avoid.mp (hℳH (hM_mem rFin))).1)
            (mem_avoid.mp (hℳH (hM_mem rFin))).2 hMr_pref hMr_not'⟩
        have her_eq : (avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).erase (M rFin) = ∅ := by
          rw [← card_eq_zero, card_erase_of_mem hMr_in]; omega
        rw [hav', her_eq, sdiff_empty] at hne; exact lt_of_lt_of_le (hstrict hne) hle'
    · refine ⟨ℋ, hav_sub, hℳH, hszH, hintH, fun B hB hBnot ↦ False.elim ?_, hle, hstrict⟩
      have hSB : finIcc n 2 (i - 1) ⊆ B := by
        simpa [i] using hprefH B hB fun l hl ↦ hBnot l (by omega)
      have hScard : #(finIcc n 2 (i - 1)) = k := by
        rw [card_finIcc (by omega) (by omega) (by omega)]; omega
      have hB_eq := (eq_of_subset_of_card_le hSB (by rw [hszH (mem_avoid.mp hB).1, hScard])).symm
      have hMr_eq := (eq_of_subset_of_card_le hMr_pref
        (by rw [hszH (mem_avoid.mp (hℳH (hM_mem rFin))).1, hScard])).symm
      exact hBnot rFin (by dsimp [rFin]; omega) (hB_eq.trans hMr_eq.symm)

private lemma phase3_switching {n k t z : ℕ} (hk : 5 ≤ k) (h2k : 2 * k < n)
    (ht3 : 3 ≤ t) (htk : t ≤ k - 1) (hz2 : 2 ≤ z) (hz_le : z ≤ k - t + 1)
    {ℋ₂ ℳ : Finset (Finset (Fin n))} (M : Fin z → Finset (Fin n))
    (hM_mem : ∀ l : Fin z, M l ∈ ℳ) (hM_surj : ∀ X ∈ ℳ, ∃ l : Fin z, M l = X)
    (hM_not : ∀ l : Fin z, (⟨t + 1 + l.val, by omega⟩ : Fin n) ∉ M l)
    (hM_other : ∀ l l' : Fin z, l' ≠ l → (⟨t + 1 + l.val, by omega⟩ : Fin n) ∈ M l')
    (hsz : (ℋ₂ : Set (Finset (Fin n))).Sized k) (hint : (ℋ₂ : Set (Finset (Fin n))).Intersecting)
    (hℳ_sub : ℳ ⊆ avoid ℋ₂ ⟨0, by omega⟩) (hℳ_ci : ∀ M' ∈ ℳ, finIcc n 2 (t + 1) ⊆ M')
    (hpref : ∀ B ∈ avoid ℋ₂ ⟨0, by omega⟩, B ∉ ℳ → finIcc n 2 (t + z + 1) ⊆ B) :
    ∃ ℋ₃ : Finset (Finset (Fin n)), avoid ℋ₃ ⟨0, by omega⟩ = ℳ ∧
      (ℋ₃ : Set (Finset (Fin n))).Sized k ∧ (ℋ₃ : Set (Finset (Fin n))).Intersecting ∧
      #ℋ₂ ≤ #ℋ₃ ∧ (avoid ℋ₂ ⟨0, by omega⟩ ≠ ℳ → #ℋ₂ < #ℋ₃) := by
  have hn0 : 0 < n := by omega
  by_cases hEq : avoid ℋ₂ ⟨0, hn0⟩ = ℳ
  · exact ⟨ℋ₂, hEq, hsz, hint, le_rfl, fun h ↦ (h hEq).elim⟩
  · obtain ⟨F₀, hF₀⟩ := sdiff_nonempty.mpr fun hsub ↦ hEq (Subset.antisymm hsub hℳ_sub)
    set t' : ℕ := t + z + 1
    have ht'_le : t' ≤ k + 1 := by
      have hc := card_le_card (hpref F₀ (mem_sdiff.mp hF₀).1 (mem_sdiff.mp hF₀).2)
      rw [card_finIcc (by omega) (by omega) (by omega),
        hsz (mem_avoid.mp (mem_sdiff.mp hF₀).1).1] at hc; omega
    have hM_tail_card : ∀ l : Fin z, #(M l \ finIcc n 2 t') = k + 2 - t' := fun l ↦ by
      let jl : Fin n := ⟨t + 1 + l.val, by omega⟩
      have hjl_in : jl ∈ finIcc n 2 t' := by rw [mem_finIcc]; dsimp [jl]; omega
      have hinter : M l ∩ finIcc n 2 t' = (finIcc n 2 t').erase jl := by
        ext x; simp only [mem_inter, mem_erase]
        refine ⟨fun ⟨hxM, hxI⟩ ↦ ⟨fun h ↦ by subst h; exact hM_not l hxM, hxI⟩,
          fun ⟨hjne, hxI⟩ ↦ ⟨?_, hxI⟩⟩
        rw [mem_finIcc] at hxI
        by_cases hxt : x.val + 1 ≤ t + 1
        · exact hℳ_ci (M l) (hM_mem l) (by rw [mem_finIcc]; omega)
        · let l' : Fin z := ⟨x.val - (t + 1), by omega⟩
          have hne' : l ≠ l' := fun h ↦ hjne (Fin.ext (by dsimp [jl]; rw [h]; dsimp [l']; omega))
          have hx_lt : t + 1 + l'.val < n := by dsimp [l']; omega
          exact (show x = ⟨t + 1 + l'.val, hx_lt⟩ from Fin.ext (by dsimp [l']; omega)) ▸
            hM_other l' l hne'
      rw [card_sdiff, inter_comm, hinter, card_erase_of_mem hjl_in,
        card_finIcc (by omega) (by omega) (by omega), hsz (mem_avoid.mp (hℳ_sub (hM_mem l))).1]
      omega
    set 𝒯 := (finIcc n (t' + 1) n).powerset.filter fun I ↦
      #I ≤ z ∧ ∀ X ∈ ℳ, ¬ Disjoint I (X \ finIcc n 2 t')
    suffices hstep : ∀ 𝒮 : Finset (Finset (Fin n)), 𝒮 ⊆ 𝒯 → ∃ ℋ : Finset (Finset (Fin n)),
        avoid ℋ ⟨0, hn0⟩ ⊆ avoid ℋ₂ ⟨0, hn0⟩ ∧ ℳ ⊆ avoid ℋ ⟨0, hn0⟩ ∧
        (ℋ : Set (Finset (Fin n))).Sized k ∧ (ℋ : Set (Finset (Fin n))).Intersecting ∧
        (∀ B ∈ avoid ℋ ⟨0, hn0⟩, B ∉ ℳ → ∀ I ∈ 𝒮, ¬ Disjoint B I) ∧
        #ℋ₂ ≤ #ℋ ∧ (avoid ℋ ⟨0, hn0⟩ ≠ avoid ℋ₂ ⟨0, hn0⟩ → #ℋ₂ < #ℋ) by
      obtain ⟨ℋ₃, hav_sub, hℳ3, hsz3, hint3, hhit3, hle3, hst3⟩ := hstep 𝒯 Subset.rfl
      have hav3_eq : avoid ℋ₃ ⟨0, hn0⟩ = ℳ := by
        refine Subset.antisymm (fun F hF ↦ ?_) hℳ3
        by_contra hFnot; have hFpref := hpref F (hav_sub hF) hFnot
        by_cases hall : ∀ l : Fin z, ((M l \ finIcc n 2 t') \ F).Nonempty
        · let f : Fin z → Fin n := fun l ↦ (hall l).choose
          have hf_mem : ∀ l : Fin z, f l ∈ (M l \ finIcc n 2 t') \ F := fun l ↦ (hall l).choose_spec
          have hI_mem : Finset.univ.image f ∈ 𝒯 := by
            refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx ↦ ?_, card_image_le.trans (by simp),
              fun X hX hd ↦ ?_⟩
            · obtain ⟨l, _, rfl⟩ := mem_image.mp hx
              obtain ⟨hxM, hxI⟩ := mem_sdiff.mp (mem_sdiff.mp (hf_mem l)).1
              have hx0 : (f l).val ≠ 0 := fun h ↦
                (mem_avoid.mp (hℳ_sub (hM_mem l))).2 ((show f l = ⟨0, hn0⟩ from Fin.ext h) ▸ hxM)
              rw [mem_finIcc] at hxI ⊢; have := (f l).isLt; omega
            · obtain ⟨l, rfl⟩ := hM_surj X hX
              exact Finset.disjoint_left.mp hd (mem_image_of_mem f (mem_univ l))
                (mem_sdiff.mp (hf_mem l)).1
          exact hhit3 F hF hFnot _ hI_mem (Finset.disjoint_right.mpr fun x hxI hxF ↦ by
            obtain ⟨l, _, rfl⟩ := mem_image.mp hxI; exact (mem_sdiff.mp (hf_mem l)).2 hxF)
        · push Not at hall; obtain ⟨l, hl⟩ := hall; rw [sdiff_eq_empty_iff_subset] at hl
          have hle_c := card_le_card (union_subset hFpref hl)
          rw [card_union_of_disjoint disjoint_sdiff_self_right,
            card_finIcc (by omega) (by omega) (by omega), hM_tail_card l,
            hsz3 (mem_avoid.mp hF).1] at hle_c; omega
      exact ⟨ℋ₃, hav3_eq, hsz3, hint3, hle3, fun hne ↦ hst3 (hav3_eq.symm ▸ hne.symm)⟩
    intro 𝒮; induction 𝒮 using Finset.induction_on with
    | empty =>
      intro _; exact ⟨ℋ₂, Subset.rfl, hℳ_sub, hsz, hint, fun _ _ _ _ h ↦ (notMem_empty _ h).elim,
        le_rfl, fun h ↦ (h rfl).elim⟩
    | @insert I 𝒮 _ ih =>
      intro hsub
      obtain ⟨ℋ, hav_sub, hℳH, hszH, hintH, hhitH, hle, hstrict⟩ :=
        ih ((subset_insert I 𝒮).trans hsub)
      obtain ⟨hI_p, hI_card, hI_hit⟩ := mem_filter.mp (hsub (mem_insert_self I 𝒮))
      have hI_tail : I ⊆ finIcc n (t' + 1) n := mem_powerset.mp hI_p
      set S := finIcc n 2 t'; set Y := finIcc n (t' + 1) n \ I
      have hYcard : #Y = n - t' - #I := by
        rw [card_sdiff_of_subset hI_tail, card_finIcc (by omega) (by omega) le_rfl]; omega
      have hScard : #S = t' - 1 := by rw [card_finIcc (by omega) (by omega) (by omega)]; omega
      have hdisjSY : Disjoint S Y := (disjoint_finIcc_of_lt (by omega)).mono_right sdiff_subset
      have hdisjSI : Disjoint S I := (disjoint_finIcc_of_lt (by omega)).mono_right hI_tail
      set a : ℕ := k - #I - 1; set b : ℕ := k + 1 - t'
      set 𝒫_a := (Y.powersetCard a).image (I ∪ ·); set 𝒫_b := (Y.powersetCard b).image (S ∪ ·)
      set 𝒜 := (link ℋ ⟨0, hn0⟩ ∩ 𝒫_a).image (· \ I)
      set ℬ := (avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).image (· \ S)
      obtain ⟨h𝒫a_card, h𝒜_sub, hℬ_sub, h𝒜_card, hℬ_card, hcrossAB⟩ :=
        bipartite_proj (a := a) (b := b) hn0 hintH disjoint_sdiff_self_right hdisjSY hdisjSI.symm
      have h𝒫a_sub : 𝒫_a ⊆ (Finset.univ.erase ⟨0, hn0⟩).powersetCard (k - 1) :=
        image_union_subset_powersetCard_erase hn0 disjoint_sdiff_self_right
          (fun h ↦ zero_notMem_finIcc (by omega) hn0 (hI_tail h))
          (fun h ↦ zero_notMem_finIcc (by omega) hn0 (mem_sdiff.mp h).1) (by omega)
      have hci : #𝒜 + #ℬ ≤ (#Y).choose a ∧ (ℬ.Nonempty → #𝒜 + #ℬ < (#Y).choose a) := by
        rcases eq_or_lt_of_le (Nat.zero_le b) with hb0 | hbpos
        · have h0 := Finset.card_add_card_le_choose_of_crossIntersecting_zero_right
            (by omega : a + 0 < #Y) h𝒜_sub (show ℬ ⊆ Y.powersetCard 0 by
              have h0' : b = 0 := hb0.symm; rw [← h0']; exact hℬ_sub) hcrossAB
          exact ⟨h0.1, fun hne ↦ h0.2 hne (by omega)⟩
        · exact cor_crossIntersecting_le (by omega) hbpos (by omega) h𝒜_sub hℬ_sub hcrossAB
            (fun _ ↦ by omega)
      have hhit_new : ∀ B ∈ avoid ℋ ⟨0, hn0⟩ \ (avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b), ¬ Disjoint B I := by
        intro B hB hdBI; obtain ⟨hBav, hBnot⟩ := mem_sdiff.mp hB
        by_cases hBM : B ∈ ℳ
        · exact hI_hit B hBM (hdBI.symm.mono_right sdiff_subset)
        · have hSB := hpref B (hav_sub hBav) hBM
          apply hBnot; refine mem_inter.mpr ⟨hBav, mem_image.mpr
            ⟨B \ S, mem_powersetCard.mpr ⟨?_, ?_⟩, union_sdiff_of_subset hSB⟩⟩
          · intro x hx; obtain ⟨hxB, hxS⟩ := mem_sdiff.mp hx
            have hx0 : x.val ≠ 0 := fun h ↦
              (mem_avoid.mp hBav).2 ((show x = ⟨0, hn0⟩ from Fin.ext h) ▸ hxB)
            refine mem_sdiff.mpr ⟨?_, fun hxI ↦ Finset.disjoint_left.mp hdBI hxB hxI⟩
            rw [mem_finIcc] at hxS ⊢; have := x.isLt; omega
          · rw [card_sdiff_of_subset hSB, hszH (mem_avoid.mp hBav).1, hScard]; omega
      obtain ⟨ℋ', hav', hsz', hint', hle', hlt'⟩ := switch_step hn0 (by omega) hszH hintH
        h𝒫a_sub Subset.rfl inter_subset_left
        (fun Q hQ B hB hd ↦ by
          obtain ⟨A, _, rfl⟩ := mem_image.mp (mem_coe.mp hQ)
          exact hhit_new B (mem_coe.mp hB) (hd.symm.mono_right subset_union_left))
        (by rw [← h𝒜_card, ← hℬ_card, h𝒫a_card]; exact hci.1)
      have hℳH' : ℳ ⊆ avoid ℋ' ⟨0, hn0⟩ := by
        rw [hav']; intro X hX; refine mem_sdiff.mpr ⟨hℳH hX, fun hXpb ↦ ?_⟩
        obtain ⟨B, hB, hXeq⟩ := mem_image.mp (mem_inter.mp hXpb).2; apply hI_hit X hX
        rw [← hXeq, union_sdiff_cancel_left (hdisjSY.mono_right (mem_powersetCard.mp hB).1)]
        exact disjoint_sdiff_self_right.mono_right (mem_powersetCard.mp hB).1
      refine ⟨ℋ', hav' ▸ sdiff_subset.trans hav_sub, hℳH', hsz', hint', fun B hB hBM J hJ ↦ ?_,
        hle.trans hle', fun hne ↦ ?_⟩
      · rcases mem_insert.mp hJ with rfl | hJS
        · exact hhit_new B (hav' ▸ hB)
        · exact hhitH B (mem_sdiff.mp (hav' ▸ hB)).1 hBM J hJS
      · by_cases hBne : (avoid ℋ ⟨0, hn0⟩ ∩ 𝒫_b).Nonempty
        · exact lt_of_le_of_lt hle
            (hlt' (by rw [← h𝒜_card, ← hℬ_card, h𝒫a_card]; exact hci.2 (hBne.image _)))
        · rw [not_nonempty_iff_eq_empty] at hBne; rw [hav', hBne, sdiff_empty] at hne
          exact lt_of_lt_of_le (hstrict hne) hle'

@[expose] public section

/-! ### 1. Core Switching Engine (`main.tex:221-286`) -/

/-- Core three-phase bipartite switching engine: for `4 ≤ k`, `2k < n`, `3 ≤ t ≤ k - 1`, any
`k`-uniform intersecting family `ℱ` on `Fin n` with `#(avoid ℱ 0) ≤ (n - 4).choose (k - 3)` and
any subfamily `ℳ ⊆ avoid ℱ 0` minimal w.r.t. common intersection with `#(commonInter n ℳ) = t`, we
have `#ℱ ≤ #(maxIntersectingWithAvoid n k ℳ)`, with uniqueness for `k ≥ 5` and the
`(ℰ_{n - 4}, 𝒥_2)` dichotomy for `k = 4, t = 3`. -/
theorem switching_engine {n k t : ℕ} (hk : 4 ≤ k) (h2k : 2 * k < n) (ht3 : 3 ≤ t) (htk : t ≤ k - 1)
    {ℱ ℳ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hav_le : #(avoid ℱ ⟨0, by omega⟩) ≤ (n - 4).choose (k - 3))
    (hℳ_sub : ℳ ⊆ avoid ℱ ⟨0, by omega⟩)
    (hℳ_min : IsMinimalCommonInter n ℳ)
    (hℳ_ci : #(commonInter n ℳ) = t) :
    let ℱ' := maxIntersectingWithAvoid n k ℳ;
    #ℱ ≤ #ℱ' ∧
      (5 ≤ k → #ℱ = #ℱ' → ℱ = ℱ') ∧
      (k = 4 → t = 3 → #ℱ = #ℱ' →
        Finset.FamilyIsomorphic ℱ (familyE n 4 (n - 4)) ∨
          Finset.FamilyIsomorphic ℱ (familyJ n 4 2)) := by
  have hn0 : 0 < n := by omega
  obtain ⟨e₀, he₀_0, hℳ₀_ci⟩ := exists_equiv_normalize_commonInter ht3 htk h2k
    (fun M hM ↦ (mem_avoid.mp (hℳ_sub hM)).2) hℳ_ci
  set ℱ₀ := ℱ.map e₀.finsetCongr.toEmbedding; set ℳ₀ := ℳ.map e₀.finsetCongr.toEmbedding
  have hℱ₀_iso : Finset.FamilyIsomorphic ℱ ℱ₀ := Finset.familyIsomorphic_iff.mpr ⟨e₀, rfl⟩
  have hℱ₀_sz : (ℱ₀ : Set (Finset (Fin n))).Sized k := hℱ₀_iso.sized_iff.mp hsz
  have hℱ₀_int : (ℱ₀ : Set (Finset (Fin n))).Intersecting := hℱ₀_iso.intersecting_iff.mp hint
  have hℱ₀_av : #(avoid ℱ₀ ⟨0, hn0⟩) ≤ (n - 4).choose (k - 3) := by
    rw [avoid_map_equiv_zero hn0 e₀ he₀_0, card_map]; exact hav_le
  have hℳ₀_sub : ℳ₀ ⊆ avoid ℱ₀ ⟨0, hn0⟩ := by
    rw [avoid_map_equiv_zero hn0 e₀ he₀_0]; exact map_subset_map.mpr hℳ_sub
  have hℱ'₀_card : #(maxIntersectingWithAvoid n k ℳ₀) = #(maxIntersectingWithAvoid n k ℳ) := by
    rw [maxIntersectingWithAvoid_map_equiv hn0 e₀ he₀_0, card_map]
  have hℱ₀_card : #ℱ₀ = #ℱ := card_map _
  obtain ⟨𝒢, h𝒢_card, h𝒢_av_eq, h𝒢_sz, h𝒢_int, hℳ₀_G, h𝒢_sh, h𝒢_rev⟩ :=
    exists_shiftedOnPrefix hn0 hℱ₀_sz hℱ₀_int hℳ₀_sub
      (fun M hM ↦ hℳ₀_ci ▸ commonInter_subset_of_mem hM)
  obtain ⟨ℋ₁_pre, hav1p_sub_G, hℳ₀_H1p, hℋ₁p_sz, hℋ₁p_int, hℋ₁p_pref, h𝒢_le_H1p, h𝒢_st_H1p⟩ :=
    phase1_switching hk h2k ht3 htk h𝒢_sz h𝒢_int h𝒢_sh (h𝒢_av_eq ▸ hℱ₀_av) hℳ₀_G
      (fun M hM ↦ hℳ₀_ci ▸ commonInter_subset_of_mem hM)
  set z : ℕ := #ℳ₀
  have hℳ₀_sz : (ℳ₀ : Set (Finset (Fin n))).Sized k := fun M hM ↦
    h𝒢_sz (mem_avoid.mp (hℳ₀_G hM)).1
  have hz_le : z ≤ k - t + 1 := by
    have h := card_le_sub_add_one_of_isMinimalCommonInter hℳ₀_sz
      (isMinimalCommonInter_map_equiv e₀ hℳ_min)
      (by rw [hℳ₀_ci, card_finIcc (by omega) (by omega) (by omega)]; omega)
    rwa [hℳ₀_ci, card_finIcc (by omega) (by omega) (by omega), show t + 1 + 1 - 2 = t by omega] at h
  have hz2 : 2 ≤ z := by
    by_contra hlt; have hle1 : z ≤ 1 := by omega
    interval_cases hz : z
    · rw [card_eq_zero.mp hz, commonInter_empty] at hℳ₀_ci
      have := congrArg Finset.card hℳ₀_ci
      rw [card_univ, Fintype.card_fin, card_finIcc (by omega) (by omega) (by omega)] at this; omega
    · obtain ⟨M, hMeq⟩ := card_eq_one.mp hz
      have hMcard : #M = k := hℳ₀_sz (hMeq ▸ mem_singleton_self M)
      rw [hMeq, commonInter_singleton] at hℳ₀_ci
      have := congrArg Finset.card hℳ₀_ci
      rw [hMcard, card_finIcc (by omega) (by omega) (by omega)] at this; omega
  let eM : Fin z ≃ {M : Finset (Fin n) // M ∈ ℳ₀} := (Fintype.equivFinOfCardEq (by simp [z])).symm
  let M₀ : Fin z → Finset (Fin n) := fun l ↦ (eM l).1
  have hM₀_mem : ∀ l : Fin z, M₀ l ∈ ℳ₀ := fun l ↦ (eM l).2
  have hM₀_surj : ∀ X ∈ ℳ₀, ∃ l : Fin z, M₀ l = X := fun X hX ↦
    ⟨eM.symm ⟨X, hX⟩, congrArg Subtype.val (eM.apply_symm_apply ⟨X, hX⟩)⟩
  have hj_ex : ∀ l : Fin z, ∃ j : Fin n, j ∉ M₀ l ∧ ∀ l' : Fin z, l' ≠ l → j ∈ M₀ l' := fun l ↦ by
    obtain ⟨j, hjn, hjall⟩ := exists_unique_missing_of_isMinimalCommonInter
      (isMinimalCommonInter_map_equiv e₀ hℳ_min) (hM₀_mem l)
    exact ⟨j, hjn, fun l' hne ↦
      hjall (M₀ l') (hM₀_mem l') fun h ↦ hne (eM.injective (Subtype.ext h))⟩
  let j : Fin z → Fin n := fun l ↦ Classical.choose (hj_ex l)
  have hj_not : ∀ l : Fin z, j l ∉ M₀ l := fun l ↦ (Classical.choose_spec (hj_ex l)).1
  have hj_other : ∀ l l' : Fin z, l' ≠ l → j l ∈ M₀ l' :=
    fun l l' hne ↦ (Classical.choose_spec (hj_ex l)).2 l' hne
  have hj_inj : Function.Injective j := fun l₁ l₂ h ↦ by
    by_contra hne; exact hj_not l₁ (h ▸ hj_other l₂ l₁ hne)
  have hj_disj : Disjoint (finIcc n 1 (t + 1)) (Finset.univ.image j) := by
    rw [Finset.disjoint_right]; intro x hx hxP
    obtain ⟨l, _, rfl⟩ := mem_image.mp hx; rw [mem_finIcc] at hxP
    by_cases h0 : (j l).val = 0
    · obtain ⟨l', hne⟩ : ∃ l' : Fin z, l' ≠ l := by
        by_cases hl0 : l.val = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      exact (mem_avoid.mp (hℳ₀_G (hM₀_mem l'))).2
        ((show j l = ⟨0, hn0⟩ from Fin.ext h0) ▸ hj_other l l' hne)
    · exact hj_not l ((hℳ₀_ci ▸ commonInter_subset_of_mem (hM₀_mem l)) (by rw [mem_finIcc]; omega))
  let target : Fin z → Fin n := fun l ↦ ⟨t + 1 + l.val, by omega⟩
  have htarget_eq : Finset.univ.image target = finIcc n (t + 2) (t + z + 1) := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_finIcc, target]
    exact ⟨fun ⟨l, h⟩ ↦ by subst h; dsimp; omega,
      fun ⟨h1, h2⟩ ↦ ⟨⟨x.val - (t + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  let eJ : Fin z ≃ {x : Fin n // x ∈ Finset.univ.image j} := Equiv.ofBijective
    (fun l ↦ ⟨j l, mem_image_of_mem j (mem_univ l)⟩)
    ⟨fun _ _ h ↦ hj_inj (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦
      let ⟨l, _, hl⟩ := mem_image.mp hx; ⟨l, Subtype.ext hl⟩⟩
  let eT : Fin z ≃ {y : Fin n // y ∈ finIcc n (t + 2) (t + z + 1)} := Equiv.ofBijective
    (fun l ↦ ⟨target l, htarget_eq ▸ mem_image_of_mem target (mem_univ l)⟩)
    ⟨fun l₁ l₂ h ↦ Fin.ext (by
      have hv := congrArg Fin.val (congrArg Subtype.val h)
      have hl1 := l₁.isLt; have hl2 := l₂.isLt; dsimp [target] at hv; omega),
      fun ⟨_, hy⟩ ↦ let ⟨l, _, hl⟩ := mem_image.mp (htarget_eq.symm ▸ hy); ⟨l, Subtype.ext hl⟩⟩
  obtain ⟨e₁, he₁_fix, he₁_j, _⟩ := exists_equiv_fix_and_map hj_disj
    (disjoint_finIcc_of_lt (by omega)) (eJ.symm.trans eT)
  have he₁_0 : e₁ ⟨0, hn0⟩ = ⟨0, hn0⟩ := he₁_fix ⟨0, hn0⟩ (by rw [mem_finIcc]; dsimp; omega)
  have he₁_jl : ∀ l : Fin z, e₁ (j l) = target l := fun l ↦ by
    have h1 := he₁_j (j l) (mem_image_of_mem j (mem_univ l))
    change e₁ (j l) = (eT (eJ.symm (eJ l))).1 at h1; rw [eJ.symm_apply_apply] at h1; exact h1
  have he₁_pref : (finIcc n 2 (t + 1)).map e₁.toEmbedding = finIcc n 2 (t + 1) :=
    map_equiv_finIcc_eq_self e₁ fun x hx ↦ he₁_fix x (finIcc_subset_finIcc (by omega) le_rfl hx)
  set ℋ₁ := ℋ₁_pre.map e₁.finsetCongr.toEmbedding; set ℳ₁ := ℳ₀.map e₁.finsetCongr.toEmbedding
  let M₁ : Fin z → Finset (Fin n) := fun l ↦ (M₀ l).map e₁.toEmbedding
  have hℋ₁_iso : Finset.FamilyIsomorphic ℋ₁_pre ℋ₁ := Finset.familyIsomorphic_iff.mpr ⟨e₁, rfl⟩
  have hℋ₁_sz : (ℋ₁ : Set (Finset (Fin n))).Sized k := hℋ₁_iso.sized_iff.mp hℋ₁p_sz
  have hℋ₁_int : (ℋ₁ : Set (Finset (Fin n))).Intersecting := hℋ₁_iso.intersecting_iff.mp hℋ₁p_int
  have hℋ₁_card : #ℋ₁ = #ℋ₁_pre := card_map _
  have hℳ₁_sub : ℳ₁ ⊆ avoid ℋ₁ ⟨0, hn0⟩ := by
    rw [avoid_map_equiv_zero hn0 e₁ he₁_0]; exact map_subset_map.mpr hℳ₀_H1p
  have hℳ₁_ci : commonInter n ℳ₁ = finIcc n 2 (t + 1) := by
    rw [commonInter_map_equiv, hℳ₀_ci, he₁_pref]
  have hℋ₁_pref : ∀ B ∈ avoid ℋ₁ ⟨0, hn0⟩, finIcc n 2 (t + 1) ⊆ B := fun B hB ↦ by
    rw [avoid_map_equiv_zero hn0 e₁ he₁_0, mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB; exact he₁_pref ▸ map_subset_map.mpr (hℋ₁p_pref B₀ hB₀)
  have hM₁_mem : ∀ l : Fin z, M₁ l ∈ ℳ₁ := fun l ↦ mem_map_of_mem _ (hM₀_mem l)
  have hM₁_surj : ∀ X ∈ ℳ₁, ∃ l : Fin z, M₁ l = X := fun X hX ↦ by
    obtain ⟨Y, hY, rfl⟩ := mem_map.mp hX; obtain ⟨l, rfl⟩ := hM₀_surj Y hY; exact ⟨l, rfl⟩
  have hM₁_not : ∀ l : Fin z, target l ∉ M₁ l := fun l hmem ↦ by
    obtain ⟨x, hx, hxe⟩ := mem_map.mp hmem
    exact hj_not l (e₁.injective (hxe.trans (he₁_jl l).symm) ▸ hx)
  have hM₁_other : ∀ l l' : Fin z, l' ≠ l → target l ∈ M₁ l' :=
    fun l l' hne ↦ he₁_jl l ▸ mem_map_of_mem _ (hj_other l l' hne)
  have hℱ'₁_card : #(maxIntersectingWithAvoid n k ℳ₁) = #(maxIntersectingWithAvoid n k ℳ) := by
    rw [maxIntersectingWithAvoid_map_equiv hn0 e₁ he₁_0, card_map, hℱ'₀_card]
  by_cases hk5 : 5 ≤ k
  · obtain ⟨ℋ₂, _, hℳ₁_H2, hℋ₂_sz, hℋ₂_int, hℋ₂_pref, hH1_le_H2, hH1_st_H2⟩ :=
      phase2_switching_ge_five hk5 h2k ht3 htk hz2 hz_le M₁ hM₁_mem hM₁_surj hM₁_not hM₁_other
        hℋ₁_sz hℋ₁_int hℳ₁_sub hℋ₁_pref
    obtain ⟨ℋ₃, hℋ₃_av, hℋ₃_sz, hℋ₃_int, hH2_le_H3, hH2_st_H3⟩ :=
      phase3_switching hk5 h2k ht3 htk hz2 hz_le M₁ hM₁_mem hM₁_surj hM₁_not hM₁_other
        hℋ₂_sz hℋ₂_int hℳ₁_H2 (fun M' hM' ↦ hℳ₁_ci ▸ commonInter_subset_of_mem hM') hℋ₂_pref
    have hℋ₃_le : #ℋ₃ ≤ #(maxIntersectingWithAvoid n k ℳ₁) :=
      card_le_card (subset_maxIntersectingWithAvoid hn0 hℋ₃_sz hℋ₃_int hℋ₃_av)
    refine ⟨by omega, fun _ hEq ↦ ?_, fun hk4 ↦ by omega⟩
    have hav1_eq : avoid ℋ₁_pre ⟨0, hn0⟩ = avoid 𝒢 ⟨0, hn0⟩ := by
      by_contra hne; exact absurd (h𝒢_st_H1p hne) (by omega)
    have hav2_eq : avoid ℋ₂ ⟨0, hn0⟩ = avoid ℋ₁ ⟨0, hn0⟩ := by
      by_contra hne; exact absurd (hH1_st_H2 hne) (by omega)
    have hav3_eq : avoid ℋ₂ ⟨0, hn0⟩ = ℳ₁ := by
      by_contra hne; exact absurd (hH2_st_H3 hne) (by omega)
    have hcard_av : #(avoid ℱ ⟨0, hn0⟩) = #ℳ := by
      have h1 : #(avoid ℋ₁ ⟨0, hn0⟩) = #ℳ₁ := by rw [← hav2_eq, hav3_eq]
      rw [avoid_map_equiv_zero hn0 e₁ he₁_0, card_map, hav1_eq, h𝒢_av_eq,
        avoid_map_equiv_zero hn0 e₀ he₀_0, card_map] at h1
      simpa [ℳ₁, ℳ₀] using h1
    exact eq_maxIntersectingWithAvoid_of_card_avoid_eq hn0 hsz hint hℳ_sub hcard_av hEq
  · have hk4 : k = 4 := by omega
    have ht3' : t = 3 := by omega
    have hz2' : z = 2 := by omega
    subst hk4 ht3'
    have hℱ'₀_iso_J2 := maxIntersectingWithAvoid_four_two_iso_familyJ h2k hz2' hℳ₀_sz
      (fun M hM ↦ (mem_avoid.mp (hℳ₀_G hM)).2) hℳ₀_ci
    have hℱ'_eq_H3 : #(maxIntersectingWithAvoid n 4 ℳ₀) = #(familyH n 4 3) := by
      rw [hℱ'₀_iso_J2.card_eq, card_familyJ_four_two_eq_familyH_three (by omega)]
    let l₀ : Fin z := ⟨0, by omega⟩; let l₁ : Fin z := ⟨1, by omega⟩
    set 𝒫_b := ((finIcc n 6 n).powersetCard 1).image (finIcc n 2 4 ∪ ·)
    have hM1_eq : M₁ l₁ = finIcc n 2 5 := by
      have hsub : finIcc n 2 5 ⊆ M₁ l₁ := fun x hx ↦ by
        rw [mem_finIcc] at hx
        by_cases hx4 : x.val + 1 ≤ 4
        · exact hℋ₁_pref (M₁ l₁) (hℳ₁_sub (hM₁_mem l₁)) (by rw [mem_finIcc]; omega)
        · exact (show x = target l₀ from Fin.ext (by dsimp [target, l₀]; omega)) ▸
            hM₁_other l₀ l₁ fun h ↦ by have := congrArg Fin.val h; dsimp [l₀, l₁] at this; omega
      exact (eq_of_subset_of_card_le hsub (by
        rw [hℋ₁_sz (mem_avoid.mp (hℳ₁_sub (hM₁_mem l₁))).1,
          card_finIcc (by omega) (by omega) (by omega)])).symm
    have hM1_not_pb : M₁ l₁ ∉ avoid ℋ₁ ⟨0, hn0⟩ ∩ 𝒫_b := fun hmem ↦ by
      obtain ⟨B, hB, hEq⟩ := mem_image.mp (mem_inter.mp hmem).2
      have h4in : target l₀ ∈ finIcc n 2 4 ∪ B := by
        rw [hEq, hM1_eq, mem_finIcc]; dsimp [target, l₀]; omega
      rcases mem_union.mp h4in with h1 | h2
      · rw [mem_finIcc] at h1; dsimp [target, l₀] at h1; omega
      · have := (mem_powersetCard.mp hB).1 h2; rw [mem_finIcc] at this; dsimp [target, l₀] at this
        omega
    have hav1_part : avoid ℋ₁ ⟨0, hn0⟩ = insert (M₁ l₁) (avoid ℋ₁ ⟨0, hn0⟩ ∩ 𝒫_b) := by
      ext B; simp only [mem_insert, mem_inter]
      refine ⟨fun hB ↦ ?_, fun h ↦ h.elim (· ▸ hℳ₁_sub (hM₁_mem l₁)) And.left⟩
      have hB4 := hℋ₁_pref B hB
      by_cases h4B : (⟨4, by omega⟩ : Fin n) ∈ B
      · left; rw [hM1_eq]
        have h5 : finIcc n 2 5 ⊆ B :=
          finIcc_insert_succ (n := n) (a := 2) (b := 4) (by omega) (by omega) ▸
            insert_subset h4B hB4
        exact (eq_of_subset_of_card_le h5 (by
          rw [hℋ₁_sz (mem_avoid.mp hB).1, card_finIcc (by omega) (by omega) (by omega)])).symm
      · right; exact ⟨hB, mem_𝒫b_of_notMem (k := 4) (i := 5) hn0 (by omega) (by omega) (by omega)
          (hℋ₁_sz (mem_avoid.mp hB).1) (mem_avoid.mp hB).2 hB4 h4B⟩
    by_cases hfull : #(avoid ℋ₁ ⟨0, hn0⟩ ∩ 𝒫_b) = n - 5
    · have hav1_sub_H3 : avoid ℋ₁ ⟨0, hn0⟩ ⊆ avoid (familyH n 4 3) ⟨0, hn0⟩ := fun B hB ↦ by
        rw [avoid_familyH hn0, mem_filter, mem_powersetCard, subset_erase]
        exact ⟨⟨⟨subset_univ _, (mem_avoid.mp hB).2⟩, hℋ₁_sz (mem_avoid.mp hB).1⟩, hℋ₁_pref B hB⟩
      have hav1_eq_H3 : avoid ℋ₁ ⟨0, hn0⟩ = avoid (familyH n 4 3) ⟨0, hn0⟩ :=
        eq_of_subset_of_card_le hav1_sub_H3 (by
          rw [hav1_part, card_insert_of_notMem hM1_not_pb, hfull,
            card_avoid_familyH (by omega) (by omega) (by omega), show 4 - 3 = 1 by rfl,
            Nat.choose_one_right]; omega)
      have hH3_max :
          familyH n 4 3 = maxIntersectingWithAvoid n 4 (avoid (familyH n 4 3) ⟨0, hn0⟩) := by
        rw [← familyE_top_eq_familyH (n := n) (k := 4) (by omega) (by omega),
          avoid_familyE (by omega) hn0, familyE_def]
      have hℋ₁_sub_H3 : ℋ₁ ⊆ familyH n 4 3 :=
        hH3_max ▸ subset_maxIntersectingWithAvoid hn0 hℋ₁_sz hℋ₁_int hav1_eq_H3
      have hℋ₁_le_H3 := card_le_card hℋ₁_sub_H3
      refine ⟨by omega, fun h5 ↦ by omega, fun _ _ hEq ↦ Or.inl ?_⟩
      have hav1p_eq : #(avoid ℋ₁_pre ⟨0, hn0⟩) = #(avoid 𝒢 ⟨0, hn0⟩) := by
        by_contra hne; exact absurd (h𝒢_st_H1p fun h ↦ hne (congrArg Finset.card h)) (by omega)
      have hℋ₁_eq_H3 : ℋ₁ = familyH n 4 3 := eq_of_subset_of_card_le hℋ₁_sub_H3 (by omega)
      have hℋ₁p_eq_H3 : ℋ₁_pre = familyH n 4 3 := Finset.map_injective _
        (hℋ₁_eq_H3.trans (map_equiv_familyH_of_fix (k := 4) (u := 3) hn0 e₁ he₁_fix).symm)
      have h𝒢_av_H3 : avoid 𝒢 ⟨0, hn0⟩ = avoid (familyH n 4 3) ⟨0, hn0⟩ := by
        rw [← hℋ₁p_eq_H3]; exact (eq_of_subset_of_card_le hav1p_sub_G hav1p_eq.ge).symm
      have h𝒢_eq_H3 : 𝒢 = familyH n 4 3 := eq_of_subset_of_card_le
        (hH3_max ▸ subset_maxIntersectingWithAvoid hn0 h𝒢_sz h𝒢_int h𝒢_av_H3) (by omega)
      have hℱ₀_eq_H3 : ℱ₀ = familyH n 4 3 := h𝒢_rev rfl rfl (by omega) hℳ₀_ci h𝒢_eq_H3
      rw [← familyE_top_eq_familyH (by omega) h2k] at hℱ₀_eq_H3
      exact hℱ₀_eq_H3 ▸ hℱ₀_iso
    · obtain ⟨ℋ₂, hav2, hsz2, hint2, hH1_le_H2, hH1_lt_H2⟩ := phase2_step (by omega) h2k (i := 5)
        le_rfl (by omega) hℋ₁_sz hℋ₁_int (hℳ₁_sub (hM₁_mem l₀))
        (hℋ₁_pref (M₁ l₀) (hℳ₁_sub (hM₁_mem l₀))) (by simpa [target, l₀] using hM₁_not l₀)
        (fun B hB _ hnot ↦ (hnot (hℋ₁_pref B hB)).elim)
      have hℳ₁_pair : ℳ₁ = {M₁ l₀, M₁ l₁} := by
        ext X; simp only [mem_insert, mem_singleton]
        refine ⟨fun hX ↦ ?_, fun h ↦ h.elim (· ▸ hM₁_mem l₀) (· ▸ hM₁_mem l₁)⟩
        obtain ⟨l, rfl⟩ := hM₁_surj X hX
        rcases Nat.eq_zero_or_pos l.val with h0 | hpos
        · left; exact congrArg M₁ (Fin.ext (by dsimp [l₀]; omega))
        · right; exact congrArg M₁ (Fin.ext (by dsimp [l₁]; omega))
      have hM0_in_pb : M₁ l₀ ∈ avoid ℋ₁ ⟨0, hn0⟩ ∩ 𝒫_b := by
        rcases mem_insert.mp (hav1_part ▸ hℳ₁_sub (hM₁_mem l₀)) with hEq | hpb
        · exact absurd (show target l₀ ∈ M₁ l₀ by
            rw [hEq, hM1_eq, mem_finIcc]; dsimp [target, l₀]; omega) (hM₁_not l₀)
        · exact hpb
      have hav2_eq : avoid ℋ₂ ⟨0, hn0⟩ = ℳ₁ := by
        rw [hav2, hℳ₁_pair]; ext B; rw [mem_sdiff, mem_erase, mem_insert, mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨hBav, hnot⟩
          rcases (hav1_part ▸ hBav) |> mem_insert.mp with rfl | hpb
          · exact Or.inr rfl
          · by_cases hBM0 : B = M₁ l₀
            · exact Or.inl hBM0
            · exact (hnot ⟨hBM0, hpb⟩).elim
        · rintro (rfl | rfl)
          · exact ⟨hav1_part.symm ▸ mem_insert_of_mem hM0_in_pb, fun h ↦ h.1 rfl⟩
          · exact ⟨hav1_part.symm ▸ mem_insert_self _ _, fun h ↦ hM1_not_pb h.2⟩
      have hℋ₂_le : #ℋ₂ ≤ #(maxIntersectingWithAvoid n 4 ℳ₁) :=
        card_le_card (subset_maxIntersectingWithAvoid hn0 hsz2 hint2 hav2_eq)
      refine ⟨by omega, fun h5 ↦ by omega, fun _ _ hEq ↦ Or.inr ?_⟩
      have hpb_card : #(avoid ℋ₁ ⟨0, hn0⟩ ∩ 𝒫_b) = 1 := by
        have hpos : 1 ≤ #(avoid ℋ₁ ⟨0, hn0⟩ ∩ 𝒫_b) := card_pos.mpr ⟨M₁ l₀, hM0_in_pb⟩
        by_contra hne
        have hlt : #ℋ₁ < #ℋ₂ := hH1_lt_H2 (by change 1 < #(avoid ℋ₁ ⟨0, hn0⟩ ∩ 𝒫_b); omega)
          fun ⟨_, _, h⟩ ↦ hfull (by simpa [𝒫_b] using h)
        omega
      have hav1_card : #(avoid ℋ₁ ⟨0, hn0⟩) = #ℳ₁ := by
        rw [hav1_part, card_insert_of_notMem hM1_not_pb, hpb_card, show #ℳ₁ = 2 by
          rw [card_map]; exact hz2']
      have hav1p_eq : #(avoid ℋ₁_pre ⟨0, hn0⟩) = #(avoid 𝒢 ⟨0, hn0⟩) := by
        by_contra hne; exact absurd (h𝒢_st_H1p fun h ↦ hne (congrArg Finset.card h)) (by omega)
      have hcard_av : #(avoid ℱ₀ ⟨0, hn0⟩) = #ℳ₀ := by
        rw [avoid_map_equiv_zero hn0 e₁ he₁_0, card_map, hav1p_eq, h𝒢_av_eq,
          card_map] at hav1_card
        exact hav1_card
      exact hℱ₀_iso.trans ((eq_maxIntersectingWithAvoid_of_card_avoid_eq hn0 hℱ₀_sz hℱ₀_int
        hℳ₀_sub hcard_av (by omega)) ▸ hℱ'₀_iso_J2)

/-! ### 2. Comparison with `ℋ_3` -/

/-- Immediate corollary of `switching_engine` applied to `familyH n k 3`: for `4 ≤ k`, `2k < n`,
`3 ≤ t ≤ k - 1`, and any `k`-uniform intersecting family `ℳ` avoiding `0` that is minimal w.r.t.
common intersection with `#(commonInter n ℳ) = t`, we have
`#(familyH n k 3) ≤ #(maxIntersectingWithAvoid n k ℳ)`, with strict inequality for `k ≥ 5`. -/
theorem card_familyH_three_le_maxIntersectingWithAvoid {n k t : ℕ}
    (hk : 4 ≤ k) (h2k : 2 * k < n) (ht3 : 3 ≤ t) (htk : t ≤ k - 1)
    {ℳ : Finset (Finset (Fin n))}
    (hℳ_sz : (ℳ : Set (Finset (Fin n))).Sized k)
    (_hℳ_int : (ℳ : Set (Finset (Fin n))).Intersecting)
    (hℳ_av : ∀ M ∈ ℳ, (⟨0, by omega⟩ : Fin n) ∉ M)
    (hℳ_min : IsMinimalCommonInter n ℳ)
    (hℳ_ci : #(commonInter n ℳ) = t) :
    #(familyH n k 3) ≤ #(maxIntersectingWithAvoid n k ℳ) ∧
      (5 ≤ k → #(familyH n k 3) < #(maxIntersectingWithAvoid n k ℳ)) := by
  have hn0 : 0 < n := by omega
  obtain ⟨e, he0, hℳe_ci_eq⟩ := exists_equiv_normalize_commonInter ht3 htk h2k hℳ_av hℳ_ci
  set ℳ_e := ℳ.map e.finsetCongr.toEmbedding
  have hℳe_ci : #(commonInter n ℳ_e) = t := by
    rw [hℳe_ci_eq, card_finIcc (by omega) (by omega) (by omega)]; omega
  have hℳe_av : ∀ M ∈ ℳ_e, (⟨0, hn0⟩ : Fin n) ∉ M := fun M hM h0 ↦ by
    obtain ⟨M₀, hM₀, rfl⟩ := mem_map.mp hM; obtain ⟨x, hx, hxe⟩ := mem_map.mp h0
    exact hℳ_av M₀ hM₀ (e.injective (hxe.trans he0.symm) ▸ hx)
  have hℳe_sub : ℳ_e ⊆ avoid (familyH n k 3) ⟨0, hn0⟩ := fun M hM ↦ by
    rw [avoid_familyH hn0, mem_filter, mem_powersetCard, subset_erase]
    have hMsz : #M = k := (Finset.familyIsomorphic_iff.mpr ⟨e, rfl⟩).sized_iff.mp hℳ_sz hM
    exact ⟨⟨⟨subset_univ _, hℳe_av M hM⟩, hMsz⟩,
      (finIcc_subset_finIcc le_rfl (by omega)).trans (hℳe_ci_eq ▸ commonInter_subset_of_mem hM)⟩
  have hav_H3 : #(avoid (familyH n k 3) ⟨0, hn0⟩) ≤ (n - 4).choose (k - 3) := by
    rw [card_avoid_familyH (by omega) (by omega) (by omega), show n - 3 - 1 = n - 4 by omega]
  have hsw := switching_engine hk h2k ht3 htk (sized_familyH n k 3)
    (intersecting_familyH (by omega) (by omega)) hav_H3 hℳe_sub
    (isMinimalCommonInter_map_equiv e hℳ_min) hℳe_ci
  have hcard_eq : #(maxIntersectingWithAvoid n k ℳ_e) = #(maxIntersectingWithAvoid n k ℳ) := by
    rw [maxIntersectingWithAvoid_map_equiv hn0 e he0, card_map]
  refine ⟨hcard_eq ▸ hsw.1, fun hk5 ↦ lt_of_le_of_ne (hcard_eq ▸ hsw.1) fun hEq ↦ ?_⟩
  have hav_eq : #(avoid (familyH n k 3) ⟨0, hn0⟩) = #ℳ_e := by
    rw [hsw.2.1 hk5 (hEq.trans hcard_eq.symm), avoid_maxIntersectingWithAvoid hn0 hℳe_av]
  rw [card_avoid_familyH (by omega) (by omega) (by omega), show n - 3 - 1 = n - 4 by omega,
    card_map] at hav_eq
  have hℳ_le : #ℳ ≤ k - 2 := by
    have h := card_le_sub_add_one_of_isMinimalCommonInter hℳ_sz hℳ_min (by omega); omega
  have hch_gt : k - 2 < (n - 4).choose (k - 3) := by
    have h1 : (k - 1).choose (k - 3) ≤ (n - 4).choose (k - 3) :=
      Nat.choose_le_choose (k - 3) (by omega)
    rw [Nat.choose_symm_of_eq_add (by omega : k - 1 = (k - 3) + 2), Nat.choose_two_right,
      show k - 1 - 1 = k - 2 by omega] at h1
    have h3 : 4 * (k - 2) ≤ (k - 1) * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
    omega
  omega

end

end Papers.arxiv_2412_07974
