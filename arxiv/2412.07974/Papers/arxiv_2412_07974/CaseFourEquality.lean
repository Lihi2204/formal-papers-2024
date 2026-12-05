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

public import Papers.arxiv_2412_07974.Prelims
import PaperLib.Combinatorics.SetFamily.LovaszShadow
import PaperLib.Combinatorics.SetFamily.Katona

/-!
# Equality Characterization for `k = 4` and Verified Erratum Witness

This module establishes the sharp high-diversity classification for `4`-uniform intersecting
families on `Fin n` (`n ≥ 9`) and records a verified counterexample to the paper's uniqueness
claim for `k = 4, t = 3`, showing that `ℋ_2` attains the same extremal cardinality while being
isomorphic to neither `ℰ_{n - 4}` nor `𝒥_2`.

## Main declarations

- `familyH_four_two_not_iso_familyE_or_familyJ`: for all `n ≥ 9`, `ℋ_2` is isomorphic to neither
  `ℰ_{n - 4}` nor `𝒥_2`.
- `thm1_4_k4_erratum_counterexample`: concrete counterexample on `Fin 9` demonstrating that `ℋ_2`
  satisfies all hypotheses and attains equality in the `k = 4, t = 3` extremal bound without being
  isomorphic to `ℰ_5` or `𝒥_2`.
- `card_le_familyH_two_and_eq_iff_iso_of_diversity_gt`: for `n ≥ 9` and any `4`-uniform
  intersecting family `ℱ` with `n - 4 < ℱ.diversity`, `#ℱ ≤ #(familyH n 4 2)`, with equality if
  and only if `ℱ` is isomorphic to `familyH n 4 2`.
-/

namespace Papers.arxiv_2412_07974

open Finset
open scoped FinsetFamily

/-! ### Private combinatorial, arithmetic, and shifting helpers -/

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  have h := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right] at h
  linarith

private lemma choose_two_gt_pred {m : ℕ} (hm : 4 ≤ m) : m - 1 < m.choose 2 := by
  have h := two_mul_choose_two m
  have h1 : 3 ≤ m - 1 := by omega
  nlinarith

private lemma katona_k4_id {m : ℕ} (hm : 8 ≤ m) :
    3 * ((m - 3).choose 3 - (m - 3)) = (m - 7) * (m - 2).choose 2 ∧
      m - 3 ≤ (m - 3).choose 3 := by
  have h2 := two_mul_choose_two (m - 2)
  rw [show m - 2 - 1 = m - 3 by omega] at h2
  have h3 : 6 * (m - 3).choose 3 = (m - 3) * (m - 4) * (m - 5) := by
    have ha := Nat.choose_succ_right_eq (m - 3) 2
    have hb := two_mul_choose_two (m - 3)
    rw [show m - 3 - 2 = m - 5 by omega] at ha
    rw [show m - 3 - 1 = m - 4 by omega] at hb
    nlinarith
  have hge : m - 3 ≤ (m - 3).choose 3 := by
    have ha : 5 ≤ m - 3 := by omega
    have hb : 4 ≤ m - 4 := by omega
    have hc : 3 ≤ m - 5 := by omega
    have hbc : 12 ≤ (m - 4) * (m - 5) := by nlinarith
    have hmul : 6 * (m - 3) ≤ (m - 3) * ((m - 4) * (m - 5)) := by nlinarith
    rw [← mul_assoc] at hmul; omega
  refine ⟨?_, hge⟩
  zify [hge, (by omega : 7 ≤ m), (by omega : 5 ≤ m), (by omega : 4 ≤ m),
    (by omega : 3 ≤ m), (by omega : 2 ≤ m)] at h2 h3 ⊢
  nlinarith

private lemma card_filter_not_disjoint_powersetCard' {α : Type*} [DecidableEq α]
    {U T : Finset α} (hTU : T ⊆ U) (r : ℕ) :
    #((U.powersetCard r).filter fun G ↦ ¬ Disjoint G T) = (#U).choose r - (#U - #T).choose r := by
  have hpart := card_filter_add_card_filter_not (s := U.powersetCard r) (fun G ↦ ¬ Disjoint G T)
  have hdisj : (U.powersetCard r).filter (fun G ↦ ¬ ¬ Disjoint G T) = (U \ T).powersetCard r := by
    ext G; simp only [mem_filter, not_not, mem_powersetCard, subset_sdiff]; tauto
  rw [hdisj, card_powersetCard, card_powersetCard, card_sdiff_of_subset hTU] at hpart
  omega

private lemma subtype_card_of_subset {α : Type*} [DecidableEq α] {Y S : Finset α} (hS : S ⊆ Y) :
    #(S.subtype (· ∈ Y)) = #S := by
  rw [← card_map (Function.Embedding.subtype (· ∈ Y))]
  congr 1; ext x
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hyS, hyx⟩ ↦ hyx ▸ hyS, fun hxS ↦ ⟨x, hS hxS, hxS, rfl⟩⟩

private lemma subtype_injOn_of_subset {α : Type*} [DecidableEq α] {Y : Finset α}
    {𝒮 : Finset (Finset α)} (hS : ∀ S ∈ 𝒮, S ⊆ Y) : Set.InjOn (Finset.subtype (· ∈ Y)) 𝒮 := by
  intro S₁ h₁ S₂ h₂ hEq
  ext x
  by_cases hx : x ∈ Y
  · simpa [mem_subtype] using Finset.ext_iff.mp hEq ⟨x, hx⟩
  · exact ⟨fun h ↦ (hx (hS S₁ (mem_coe.mp h₁) h)).elim,
      fun h ↦ (hx (hS S₂ (mem_coe.mp h₂) h)).elim⟩

private lemma min_card_le_choose_pred_on {α : Type*} [DecidableEq α] {Y : Finset α} {r : ℕ}
    (hr : 1 ≤ r) (h2r : 2 * r ≤ #Y) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜 ⊆ Y.powersetCard r) (hℬ : ℬ ⊆ Y.powersetCard r)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    min #𝒜 #ℬ ≤ (#Y - 1).choose (r - 1) := by
  let lift : Finset α → Finset {x : α // x ∈ Y} := Finset.subtype (· ∈ Y)
  have hAc : #(𝒜.image lift) = #𝒜 :=
    card_image_of_injOn (subtype_injOn_of_subset fun S hS ↦ (mem_powersetCard.mp (h𝒜 hS)).1)
  have hBc : #(ℬ.image lift) = #ℬ :=
    card_image_of_injOn (subtype_injOn_of_subset fun S hS ↦ (mem_powersetCard.mp (hℬ hS)).1)
  have hAsz : (𝒜.image lift : Set (Finset {x : α // x ∈ Y})).Sized r := by
    intro A' hA'; obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨hAY, hAcard⟩ := mem_powersetCard.mp (h𝒜 hA); rw [subtype_card_of_subset hAY, hAcard]
  have hBsz : (ℬ.image lift : Set (Finset {x : α // x ∈ Y})).Sized r := by
    intro B' hB'; obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    obtain ⟨hBY, hBcard⟩ := mem_powersetCard.mp (hℬ hB); rw [subtype_card_of_subset hBY, hBcard]
  have hcr : Set.CrossIntersecting (𝒜.image lift : Set (Finset {x : α // x ∈ Y})) (ℬ.image lift) :=
    fun A' hA' B' hB' hdisj ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
      obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
      apply hcross hA hB
      rw [Finset.disjoint_left]; intro x hxA hxB
      have hxY : x ∈ Y := (mem_powersetCard.mp (h𝒜 hA)).1 hxA
      exact Finset.disjoint_left.mp hdisj
        (mem_subtype.mpr hxA : (⟨x, hxY⟩ : {y // y ∈ Y}) ∈ lift A)
        (mem_subtype.mpr hxB : (⟨x, hxY⟩ : {y // y ∈ Y}) ∈ lift B)
  have hmin := Finset.min_card_le_choose_pred_of_sized_crossIntersecting hr
    (by rw [Fintype.card_coe]; exact h2r) hAsz hBsz hcr
  rwa [hAc, hBc, Fintype.card_coe] at hmin

private lemma card_avoid_le_card_avoid_coordShift {n : ℕ} {i j x : Fin n} (hxi : x ≠ i)
    (ℱ : Finset (Finset (Fin n))) :
    #(avoid ℱ x) ≤ #(avoid (Finset.coordShift i j ℱ) x) := by
  by_cases hxj : x = j
  · subst hxj
    have hsub : (Finset.coordShift i x ℱ).filter (x ∈ ·) ⊆ ℱ.filter (x ∈ ·) := fun A hA ↦ by
      obtain ⟨hAsh, hxA⟩ := mem_filter.mp hA
      rcases Finset.mem_coordShift.mp hAsh with ⟨hAℱ, _⟩ | ⟨_, _, hxnot, _⟩
      · exact mem_filter.mpr ⟨hAℱ, hxA⟩
      · exact (hxnot hxA).elim
    have hle := card_le_card hsub
    have h1 := card_filter_add_card_filter_not (s := ℱ) (x ∈ ·)
    have h2 := card_filter_add_card_filter_not (s := Finset.coordShift i x ℱ) (x ∈ ·)
    rw [Finset.card_coordShift] at h2; rw [avoid_def, avoid_def]; omega
  · rw [card_avoid_coordShift_of_ne hxi hxj]

private lemma diversity_coordShift_eq_card_avoid_fst {n : ℕ} (hn : 0 < n) {i j : Fin n}
    {ℱ : Finset (Finset (Fin n))} (hlt : (Finset.coordShift i j ℱ).diversity < ℱ.diversity) :
    (Finset.coordShift i j ℱ).diversity = #(avoid (Finset.coordShift i j ℱ) i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := exists_card_avoid_eq_diversity (Finset.coordShift i j ℱ)
  by_cases hxi : x = i
  · rw [← hx, hxi]
  · have h1 := diversity_le_card_avoid ℱ x
    have h2 := card_avoid_le_card_avoid_coordShift (i := i) (j := j) hxi ℱ
    omega

private lemma coordSum_coordShift_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} (hne : Finset.coordShift i j ℱ ≠ ℱ) :
    (∑ A ∈ Finset.coordShift i j ℱ, ∑ x ∈ A, x.val) < ∑ A ∈ ℱ, ∑ x ∈ A, x.val := by
  let M : Finset (Finset (Fin n)) :=
    ℱ.filter fun A ↦ i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ
  let S : Finset (Finset (Fin n)) := ℱ \ M
  let swapF : Finset (Fin n) → Finset (Fin n) := fun A ↦ insert i (A.erase j)
  have hsh_eq : Finset.coordShift i j ℱ = S ∪ M.image swapF := by
    ext A
    simp only [Finset.mem_coordShift, mem_union, mem_sdiff, mem_filter, mem_image, S, M, swapF]
    constructor
    · rintro (⟨hA, hfix⟩ | ⟨hAn, hiA, hjA, hB⟩)
      · exact Or.inl ⟨hA, fun ⟨_, hi, hj, hnot⟩ ↦ hnot (hfix hi hj)⟩
      · refine Or.inr ⟨insert j (A.erase i), ⟨hB, ?_, mem_insert_self j _, ?_⟩, ?_⟩
        · intro hi; rcases mem_insert.mp hi with h | h
          · exact hij.ne h
          · exact notMem_erase i _ h
        · rwa [erase_insert (mt mem_of_mem_erase hjA), insert_erase hiA]
        · rw [erase_insert (mt mem_of_mem_erase hjA), insert_erase hiA]
    · rintro (⟨hA, hnotM⟩ | ⟨B, ⟨hB, hiB, hjB, hnot⟩, rfl⟩)
      · exact Or.inl ⟨hA, fun hi hj ↦ by_contra fun hn ↦ hnotM ⟨hA, hi, hj, hn⟩⟩
      · refine Or.inr ⟨hnot, mem_insert_self i _, ?_, ?_⟩
        · intro hj; rcases mem_insert.mp hj with h | h
          · exact hij.ne.symm h
          · exact notMem_erase j _ h
        · rwa [erase_insert (mt mem_of_mem_erase hiB), insert_erase hjB]
  have hdisj : Disjoint S (M.image swapF) := by
    rw [Finset.disjoint_left]; intro A hAS hAM
    obtain ⟨B, hBM, rfl⟩ := mem_image.mp hAM
    exact (mem_filter.mp hBM).2.2.2 (mem_sdiff.mp hAS).1
  have hinj : Set.InjOn swapF M := fun A₁ h₁ A₂ h₂ hEq ↦ by
    obtain ⟨_, hi₁, hj₁, _⟩ := mem_filter.mp (mem_coe.mp h₁)
    obtain ⟨_, hi₂, hj₂, _⟩ := mem_filter.mp (mem_coe.mp h₂)
    have h1 := congrArg (fun X ↦ insert j (X.erase i)) hEq
    dsimp only [swapF] at h1
    rwa [erase_insert (mt mem_of_mem_erase hi₁), insert_erase hj₁,
      erase_insert (mt mem_of_mem_erase hi₂), insert_erase hj₂] at h1
  have hMne : M.Nonempty := by
    by_contra hEmp; rw [not_nonempty_iff_eq_empty] at hEmp
    apply hne; rw [hsh_eq, hEmp, image_empty, union_empty]; dsimp only [S]; rw [hEmp, sdiff_empty]
  rw [hsh_eq, sum_union hdisj, sum_image hinj]
  conv_rhs => rw [← sdiff_union_of_subset (filter_subset _ ℱ : M ⊆ ℱ), sum_union sdiff_disjoint]
  refine Nat.add_lt_add_left (Finset.sum_lt_sum_of_nonempty hMne fun A hA ↦ ?_) _
  obtain ⟨_, hiA, hjA, _⟩ := mem_filter.mp hA
  dsimp only [swapF]; rw [sum_insert (mt mem_of_mem_erase hiA)]
  have hsumA := add_sum_erase A (fun x : Fin n ↦ x.val) hjA
  have hlt : i.val < j.val := hij
  omega

private lemma choose_real_lt_choose_real_two {K : ℕ} (hK : 3 ≤ K) {x : ℝ}
    (hx_lo : (K : ℝ) ≤ x) (hx_hi : x < ((K + 2 : ℕ) : ℝ)) :
    Ring.choose x K < Ring.choose x 2 := by
  let P : ℝ → ℝ := fun t ↦ ∏ r ∈ Finset.Ico 2 K, (t - (r : ℝ))
  have hch2 : ∀ t : ℝ, Ring.choose t 2 = t * (t - 1) * (1 / 2) := by
    intro t; rw [Ring.choose_real_eq_prod, Finset.prod_range_succ, Finset.prod_range_one]
    simp; ring
  have hchK : ∀ t : ℝ, Ring.choose t K = t * (t - 1) * (P t / (K.factorial : ℝ)) := by
    intro t; rw [Ring.choose_real_eq_prod]
    have h1 := Finset.prod_range_mul_prod_Ico (fun r : ℕ ↦ t - (r : ℝ)) (by omega : 2 ≤ K)
    rw [Finset.prod_range_succ, Finset.prod_range_one] at h1
    rw [← h1, mul_div_assoc]; simp [P]
  have htop_eq : Ring.choose ((K + 2 : ℕ) : ℝ) K = Ring.choose ((K + 2 : ℕ) : ℝ) 2 := by
    rw [Ring.choose_natCast, Ring.choose_natCast]
    exact_mod_cast (Nat.choose_symm_of_eq_add (by omega : K + 2 = 2 + K)).symm
  have htop_pos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) * (((K + 2 : ℕ) : ℝ) - 1) := by
    have : (3 : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ K + 2)
    nlinarith
  have hP_top : P ((K + 2 : ℕ) : ℝ) / (K.factorial : ℝ) = 1 / 2 := by
    rw [hchK, hch2] at htop_eq; exact mul_left_cancel₀ htop_pos.ne' htop_eq
  have hP_lt : P x < P ((K + 2 : ℕ) : ℝ) := by
    dsimp only [P]
    have h2m : 2 ∈ Finset.Ico 2 K := mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [← mul_prod_erase _ _ h2m, ← mul_prod_erase _ _ h2m]
    have hpos : 0 < ∏ r ∈ (Finset.Ico 2 K).erase 2, (x - (r : ℝ)) := Finset.prod_pos fun r hr ↦ by
      have : (r : ℝ) < (K : ℝ) := by exact_mod_cast (mem_Ico.mp (mem_of_mem_erase hr)).2
      linarith
    have hle : (∏ r ∈ (Finset.Ico 2 K).erase 2, (x - (r : ℝ))) ≤
        ∏ r ∈ (Finset.Ico 2 K).erase 2, (((K + 2 : ℕ) : ℝ) - (r : ℝ)) :=
      Finset.prod_le_prod₀ (fun r hr ↦ by
        have : (r : ℝ) < (K : ℝ) := by exact_mod_cast (mem_Ico.mp (mem_of_mem_erase hr)).2
        linarith) (fun _ _ ↦ by linarith)
    have h2pos : (0 : ℝ) < x - (2 : ℕ) := by
      have : (3 : ℝ) ≤ x := le_trans (by exact_mod_cast hK) hx_lo
      norm_num; linarith
    nlinarith
  have hx_pos : (0 : ℝ) < x * (x - 1) := by
    have : (3 : ℝ) ≤ x := le_trans (by exact_mod_cast hK) hx_lo
    nlinarith
  rw [hchK, hch2]
  exact mul_lt_mul_of_pos_left
    (hP_top ▸ div_lt_div_of_pos_right hP_lt (by exact_mod_cast Nat.factorial_pos K)) hx_pos

private lemma equiv_triple_to_zero_one_two {n : ℕ} (hn : 3 ≤ n) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin n ≃ Fin n, e a = ⟨0, by omega⟩ ∧ e b = ⟨1, by omega⟩ ∧ e c = ⟨2, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩; let z2 : Fin n := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ by have := congrArg Fin.val h; simp [z0, z1] at this
  have h02 : z0 ≠ z2 := fun h ↦ by have := congrArg Fin.val h; simp [z0, z2] at this
  have h12 : z1 ≠ z2 := fun h ↦ by have := congrArg Fin.val h; simp [z1, z2] at this
  let e1 := Equiv.swap a z0
  have hu1_ne0 : e1 b ≠ z0 := fun h ↦ hab (e1.injective ((Equiv.swap_apply_left a z0).trans h.symm))
  have hu2_ne0 : e1 c ≠ z0 := fun h ↦ hac (e1.injective ((Equiv.swap_apply_left a z0).trans h.symm))
  let e2 := Equiv.swap (e1 b) z1
  have he2_0 : e2 z0 = z0 := Equiv.swap_apply_of_ne_of_ne hu1_ne0.symm h01
  have hv2_ne0 : e2 (e1 c) ≠ z0 := fun h ↦ hu2_ne0 (e2.injective (h.trans he2_0.symm))
  have hv2_ne1 : e2 (e1 c) ≠ z1 := fun h ↦
    hbc (e1.injective (e2.injective ((Equiv.swap_apply_left (e1 b) z1).trans h.symm)))
  let e3 := Equiv.swap (e2 (e1 c)) z2
  refine ⟨(e1.trans e2).trans e3, ?_, ?_, ?_⟩
  · simp [e1, he2_0, e3, Equiv.swap_apply_of_ne_of_ne hv2_ne0.symm h02, z0]
  · simp [e2, e3, Equiv.swap_apply_of_ne_of_ne hv2_ne1.symm h12, z1]
  · simp [e3, z2]

private lemma mem_familyH_four_two_iff_card_inter {n : ℕ} (hn : 3 ≤ n) {A : Finset (Fin n)} :
    A ∈ familyH n 4 2 ↔ #A = 4 ∧ 2 ≤ #(A ∩ finIcc n 1 3) := by
  have hn0 : 0 < n := by omega
  let z0 : Fin n := ⟨0, hn0⟩
  have h13 : finIcc n 1 3 = insert z0 (finIcc n 2 3) := by
    ext x; simp only [mem_finIcc, mem_insert, Fin.ext_iff, z0]; omega
  have h23c : #(finIcc n 2 3) = 2 := by rw [card_finIcc (by omega) (by omega) hn]
  have h0not : z0 ∉ finIcc n 2 3 := zero_notMem_finIcc (by omega) hn0
  rw [mem_familyH hn0, show (2 + 1 : ℕ) = 3 by rfl]
  refine and_congr_right fun _ ↦ ?_
  by_cases h0 : z0 ∈ A
  · rw [h13, inter_insert_of_mem h0, card_insert_of_notMem (fun h ↦ h0not (mem_inter.mp h).2)]
    constructor
    · rintro (hsub | ⟨_, hhit⟩)
      · have := card_le_card (subset_inter hsub Subset.rfl); omega
      · obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp hhit
        have := card_pos.mpr ⟨x, hx⟩; omega
    · intro hge
      exact Or.inr ⟨h0, not_disjoint_iff_nonempty_inter.mpr (card_pos.mp (by omega))⟩
  · rw [h13, inter_insert_of_notMem h0]
    constructor
    · rintro (hsub | ⟨h0', _⟩)
      · rw [inter_eq_right.mpr hsub, h23c]
      · exact (h0 h0').elim
    · intro hge
      exact Or.inl
        ((eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := finIcc n 2 3))
          (by omega)) ▸ inter_subset_left)

private lemma card_familyH_four_two_eq {n : ℕ} (hn : 8 < n) :
    #(familyH n 4 2) = (n - 1).choose 3 - (n - 4).choose 3 + (n - 4) := by
  rw [← card_familyH_three_eq_two (by omega) (by omega),
    card_familyH (by omega) (by omega) (by omega),
    show n - 3 - 1 = n - 4 by omega, show 4 - 3 = 1 by rfl, Nat.choose_one_right]

/-! ### Lemma A: intermediate diversity `n - 4 < ℱ.diversity ≤ (n - 3).choose 2` -/

private lemma case4_mid_diversity {n : ℕ} (hn : 8 < n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv_lo : n - 4 < ℱ.diversity)
    (hdiv_hi : ℱ.diversity ≤ (n - 3).choose 2) :
    #ℱ ≤ #(familyH n 4 2) ∧
      (#ℱ = #(familyH n 4 2) → Finset.FamilyIsomorphic ℱ (familyH n 4 2)) := by
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨x₀, hx₀⟩ := exists_card_avoid_eq_diversity ℱ
  set Y : Finset (Fin n) := Finset.univ.erase x₀
  have hYcard : #Y = n - 1 := by rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
  set 𝒜 := link ℱ x₀
  set ℬ := avoid ℱ x₀
  have h𝒜_sub : 𝒜 ⊆ Y.powersetCard 3 := link_subset_powersetCard_erase hsz x₀
  have hℬ_sub : ℬ ⊆ Y.powersetCard 4 := avoid_subset_powersetCard_erase hsz x₀
  have hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) ℬ :=
    crossIntersecting_link_avoid hint x₀
  have hsum : #ℬ + #𝒜 = #ℱ := card_avoid_add_card_link ℱ x₀
  have hℬ_gt : (#Y - 3).choose (4 - 3) < #ℬ := by
    rw [hYcard, show n - 1 - 3 = n - 4 by omega, show 4 - 3 = 1 by rfl, Nat.choose_one_right, hx₀]
    exact hdiv_lo
  have hℬ_hi : #ℬ ≤ (#Y - (4 + 1 - 3)).choose (3 - 1) := by
    rw [hYcard, show 4 + 1 - 3 = 2 by rfl, show n - 1 - 2 = n - 3 by omega, hx₀]; exact hdiv_hi
  have hkz := Finset.card_add_card_le_choose_sub_add_of_crossIntersecting
    (a := 3) (b := 4) (j := 3) (by omega) (by omega) (by rw [hYcard]; omega)
    (by omega) (by omega) h𝒜_sub hℬ_sub hcross hℬ_gt.le (fun _ ↦ hℬ_hi)
  have hrhs_eq :
      (#Y).choose 3 - (#Y - 3).choose 3 + (#Y - 3).choose (4 - 3) = #(familyH n 4 2) := by
    rw [hYcard, card_familyH_four_two_eq hn, show n - 1 - 3 = n - 4 by omega,
      show 4 - 3 = 1 by rfl, Nat.choose_one_right]
  refine ⟨by omega, fun hEq ↦ ?_⟩
  have hℬ_eq : #ℬ = (n - 3).choose 2 := by
    by_contra hne
    have := hkz.2 hℬ_gt (fun ⟨_, heq⟩ ↦ by
      rw [hYcard, show n - 1 + 3 - 4 - 1 = n - 3 by omega] at heq; exact hne heq)
    omega
  have h𝒜_eq : #𝒜 = (n - 1).choose 3 - (n - 3).choose 3 := by
    have hH2 := card_familyH (n := n) (k := 4) (u := 2) (by omega) (by omega) (by omega)
    rw [show n - 2 - 1 = n - 3 by omega, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl] at hH2
    have := Nat.choose_le_choose 3 (by omega : n - 3 ≤ n - 1)
    omega
  -- Lift `𝒜, ℬ` to `{x : Fin n // x ∈ Y}` and apply Kruskal-Katona + Lovász equality
  let liftY : Finset (Fin n) → Finset {x : Fin n // x ∈ Y} := Finset.subtype (· ∈ Y)
  let 𝒜' := 𝒜.image liftY; let ℬ' := ℬ.image liftY
  have h𝒜'_card : #𝒜' = #𝒜 :=
    card_image_of_injOn (subtype_injOn_of_subset fun S hS ↦ (mem_powersetCard.mp (h𝒜_sub hS)).1)
  have hℬ'_card : #ℬ' = #ℬ :=
    card_image_of_injOn (subtype_injOn_of_subset fun S hS ↦ (mem_powersetCard.mp (hℬ_sub hS)).1)
  have h𝒜'_sz : (𝒜' : Set (Finset {x : Fin n // x ∈ Y})).Sized 3 := by
    intro A' hA'; obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨hAY, hAc⟩ := mem_powersetCard.mp (h𝒜_sub hA); rw [subtype_card_of_subset hAY, hAc]
  have hℬ'_sz : (ℬ' : Set (Finset {x : Fin n // x ∈ Y})).Sized 4 := by
    intro B' hB'; obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    obtain ⟨hBY, hBc⟩ := mem_powersetCard.mp (hℬ_sub hB); rw [subtype_card_of_subset hBY, hBc]
  have hcross' : Set.CrossIntersecting (ℬ' : Set (Finset {x : Fin n // x ∈ Y})) 𝒜' := by
    intro B' hB' A' hA' hdisj
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    apply hcross hA hB; rw [Finset.disjoint_left]; intro x hxA hxB
    have hxY : x ∈ Y := (mem_powersetCard.mp (h𝒜_sub hA)).1 hxA
    exact Finset.disjoint_left.mp hdisj
      (mem_subtype.mpr hxB : (⟨x, hxY⟩ : {y // y ∈ Y}) ∈ liftY B)
      (mem_subtype.mpr hxA : (⟨x, hxY⟩ : {y // y ∈ Y}) ∈ liftY A)
  have hcardY : Fintype.card {x : Fin n // x ∈ Y} = n - 1 := by rw [Fintype.card_coe, hYcard]
  have hkk := Finset.card_add_card_shadow_iterate_compls_le_choose
    (a := 4) (b := 3) (by rw [hcardY]; omega) hℬ'_sz h𝒜'_sz hcross'
  rw [hcardY, h𝒜'_card, show n - 1 - 4 - 3 = n - 8 by omega] at hkk
  have hshad_le : #(∂^[n - 8] (ℬ'ᶜˢ)) ≤ (n - 3).choose 3 := by
    have := Nat.choose_le_choose 3 (by omega : n - 3 ≤ n - 1); omega
  have hℬ'cs_sz : (ℬ'ᶜˢ : Set (Finset {x : Fin n // x ∈ Y})).Sized (n - 5) := by
    simpa [hcardY, show n - 1 - 4 = n - 5 by omega] using hℬ'_sz.compls
  have hℬ'cs_card : #(ℬ'ᶜˢ) = (n - 3).choose (n - 5) := by
    rw [card_compls, hℬ'_card, hℬ_eq, ← Nat.choose_symm (by omega : 2 ≤ n - 3),
      show n - 3 - 2 = n - 5 by omega]
  have hshad1_ge : (n - 3).choose (n - 6) ≤ #(∂ (ℬ'ᶜˢ)) := by
    have h1 := Finset.choose_pred_le_card_shadow (r := n - 5) (t := ((n - 3 : ℕ) : ℝ))
      (by omega) (by exact_mod_cast (by omega : n - 5 ≤ n - 3)) hℬ'cs_sz
      (by rw [Ring.choose_natCast, hℬ'cs_card])
    rw [Ring.choose_natCast, show n - 5 - 1 = n - 6 by omega] at h1
    exact_mod_cast h1
  have hshad1_eq : #(∂ (ℬ'ᶜˢ)) = (n - 3).choose (n - 6) := by
    refine le_antisymm ?_ hshad1_ge
    by_contra! hgt
    obtain ⟨t, ht_ge, ht_eq⟩ := Ring.exists_choose_real_eq (r := n - 6) (by omega)
      (Nat.cast_nonneg #(∂ (ℬ'ᶜˢ)))
    have ht_gt : ((n - 3 : ℕ) : ℝ) < t := by
      by_contra! hle
      have h1 := Ring.strictMonoOn_choose_real (r := n - 6) (by omega) ht_ge
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : n - 6 - 1 ≤ n - 3) :
          ((n - 6 - 1 : ℕ) : ℝ) ≤ ((n - 3 : ℕ) : ℝ)))
      have hgtR : ((n - 3).choose (n - 6) : ℝ) < (#(∂ (ℬ'ᶜˢ)) : ℝ) := by exact_mod_cast hgt
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [Ring.choose_natCast] at ht_eq; linarith
      · have h2 := h1 hlt; dsimp only at h2; rw [Ring.choose_natCast, ht_eq] at h2; linarith
    have hiter := Finset.choose_sub_le_card_shadow_iterate (r := n - 6) (k := n - 9)
      (by omega) (le_trans (by exact_mod_cast (by omega : n - 6 ≤ n - 3)) ht_gt.le)
      (by simpa [show n - 5 - 1 = n - 6 by omega] using hℬ'cs_sz.shadow) ht_eq.le
    rw [show n - 6 - (n - 9) = 3 by omega,
      ← Function.iterate_succ_apply (f := shadow) (n - 9) (ℬ'ᶜˢ),
      Nat.succ_eq_add_one, show n - 9 + 1 = n - 8 by omega] at hiter
    have hmono3 := Ring.strictMonoOn_choose_real (r := 3) (by omega)
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 3 - 1 ≤ n - 3) :
        ((3 - 1 : ℕ) : ℝ) ≤ ((n - 3 : ℕ) : ℝ)))
      (Set.mem_Ici.mpr (le_trans (by exact_mod_cast (by omega : 3 - 1 ≤ n - 3) :
        ((3 - 1 : ℕ) : ℝ) ≤ ((n - 3 : ℕ) : ℝ)) ht_gt.le)) ht_gt
    dsimp only at hmono3; rw [Ring.choose_natCast] at hmono3
    have hleR : (#(∂^[n - 8] (ℬ'ᶜˢ)) : ℝ) ≤ ((n - 3).choose 3 : ℝ) := by exact_mod_cast hshad_le
    linarith
  obtain ⟨M, hMcard, hℬ'cs_eq⟩ :=
    (Finset.card_shadow_eq_choose_pred_iff_exists_eq_powersetCard (r := n - 5) (t := n - 3)
      (by omega) (by omega) hℬ'cs_sz hℬ'cs_card).mp
      (by simpa [show n - 5 - 1 = n - 6 by omega] using hshad1_eq)
  set T : Finset (Fin n) := Mᶜ.map (Function.Embedding.subtype (· ∈ Y))
  have hTcard : #T = 2 := by rw [card_map, card_compl, hcardY, hMcard]; omega
  have hTY : T ⊆ Y := fun x hx ↦ by obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.2
  have hℬ_eq_filt : ℬ = (Y.powersetCard 4).filter (T ⊆ ·) := by
    ext B; simp only [mem_filter, mem_powersetCard]; constructor
    · intro hB; obtain ⟨hBY, hBcard⟩ := mem_powersetCard.mp (hℬ_sub hB)
      refine ⟨⟨hBY, hBcard⟩, fun x hxT ↦ ?_⟩
      obtain ⟨y, hyM, rfl⟩ := mem_map.mp hxT
      have hsubM : (liftY B)ᶜ ⊆ M := (mem_powersetCard.mp (by
        rw [← hℬ'cs_eq, mem_compls, compl_compl]; exact mem_image_of_mem liftY hB)).1
      exact mem_subtype.mp (by_contra fun hnot ↦ (mem_compl.mp hyM) (hsubM (mem_compl.mpr hnot)))
    · rintro ⟨⟨hBY, hBcard⟩, hTB⟩
      have hB'cs : (liftY B)ᶜ ∈ ℬ'ᶜˢ := by
        rw [hℬ'cs_eq, mem_powersetCard]
        refine ⟨fun y hy ↦ by_contra fun hyM ↦ (mem_compl.mp hy) (mem_subtype.mpr
          (hTB (mem_map.mpr ⟨y, mem_compl.mpr hyM, rfl⟩))),
          by rw [card_compl, hcardY, subtype_card_of_subset hBY, hBcard]; omega⟩
      rw [mem_compls, compl_compl] at hB'cs
      obtain ⟨B₁, hB₁, hB₁eq⟩ := mem_image.mp hB'cs
      have heq : B₁ = B := by
        ext x; by_cases hx : x ∈ Y
        · simpa [liftY, mem_subtype] using Finset.ext_iff.mp hB₁eq ⟨x, hx⟩
        · exact ⟨fun h ↦ (hx ((mem_powersetCard.mp (hℬ_sub hB₁)).1 h)).elim,
            fun h ↦ (hx (hBY h)).elim⟩
      exact heq ▸ hB₁
  have h𝒜_eq_filt : 𝒜 = (Y.powersetCard 3).filter fun A ↦ ¬ Disjoint A T := by
    refine eq_of_subset_of_card_le (fun A hA ↦ ?_) (by
      rw [card_filter_not_disjoint_powersetCard' hTY, hYcard, hTcard,
        show n - 1 - 2 = n - 3 by omega, h𝒜_eq])
    obtain ⟨hAY, hAcard⟩ := mem_powersetCard.mp (h𝒜_sub hA)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hAY, hAcard⟩, fun hdisj ↦ ?_⟩
    set R := (Y \ T) \ A
    have hRcard : 2 ≤ #R := by
      have h1 : #(Y \ T) = n - 3 := by rw [card_sdiff_of_subset hTY, hYcard, hTcard]; omega
      have h2 : #(Y \ T) ≤ #R + #A :=
        (card_le_card fun x hx ↦ by
          by_cases hxA : x ∈ A
          · exact mem_union_right _ hxA
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxA⟩)).trans (card_union_le R A)
      omega
    obtain ⟨S, hSR, hScard⟩ := exists_subset_card_eq hRcard
    have hdisjTS : Disjoint T S :=
      Finset.disjoint_left.mpr fun _ hxT hxS ↦ (mem_sdiff.mp (mem_sdiff.mp (hSR hxS)).1).2 hxT
    have hdisjAS : Disjoint A S :=
      Finset.disjoint_left.mpr fun _ hxA hxS ↦ (mem_sdiff.mp (hSR hxS)).2 hxA
    have hBmem : T ∪ S ∈ ℬ := by
      rw [hℬ_eq_filt, mem_filter, mem_powersetCard]
      exact ⟨⟨union_subset hTY fun _ hx ↦ (mem_sdiff.mp (mem_sdiff.mp (hSR hx)).1).1,
        by rw [card_union_of_disjoint hdisjTS, hTcard, hScard]⟩, subset_union_left⟩
    exact hcross hA hBmem (disjoint_union_right.mpr ⟨hdisj, hdisjAS⟩)
  -- Characterize `ℱ` by `2 ≤ #(F ∩ insert x₀ T)` and map `insert x₀ T ↦ finIcc n 1 3`
  have hx₀notT : x₀ ∉ T := fun h ↦ (mem_erase.mp (hTY h)).1 rfl
  have hmem_ℱ : ∀ F : Finset (Fin n), F ∈ ℱ ↔ #F = 4 ∧ 2 ≤ #(F ∩ insert x₀ T) := by
    intro F; by_cases h0F : x₀ ∈ F
    · have hlink_iff : F ∈ ℱ ↔ F.erase x₀ ∈ 𝒜 := by
        simp only [𝒜, mem_link, notMem_erase, not_false_eq_true, true_and, insert_erase h0F]
      rw [hlink_iff, h𝒜_eq_filt, mem_filter, mem_powersetCard, subset_erase,
        card_erase_of_mem h0F, inter_insert_of_mem h0F,
        card_insert_of_notMem (fun h ↦ hx₀notT (mem_inter.mp h).2)]
      have hdisj_iff : ¬ Disjoint (F.erase x₀) T ↔ 1 ≤ #(F ∩ T) := by
        rw [not_disjoint_iff_nonempty_inter, ← card_pos]
        have heq : F.erase x₀ ∩ T = F ∩ T := by
          ext x; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨fun h ↦ hx₀notT (h ▸ h2), h1⟩, h2⟩⟩
        rw [heq]; omega
      rw [hdisj_iff]
      have hpos : 1 ≤ #F := card_pos.mpr ⟨x₀, h0F⟩
      simp only [subset_univ, notMem_erase, not_false_eq_true, and_self, true_and]
      omega
    · have hav_iff : F ∈ ℱ ↔ F ∈ ℬ := by simp only [ℬ, mem_avoid, h0F, not_false_eq_true, and_true]
      rw [hav_iff, hℬ_eq_filt, mem_filter, mem_powersetCard, subset_erase,
        inter_insert_of_notMem h0F]
      simp only [subset_univ, h0F, not_false_eq_true, and_self, true_and]
      exact and_congr_right fun _ ↦
        ⟨fun hsub ↦ by rw [inter_eq_right.mpr hsub, hTcard],
          fun hge ↦ (eq_of_subset_of_card_le (inter_subset_right (s₁ := F) (s₂ := T))
            (by omega)) ▸ inter_subset_left⟩
  obtain ⟨t₁, t₂, htne, hTeq⟩ := card_eq_two.mp hTcard
  have hx₀t₁ : x₀ ≠ t₁ := fun h ↦ hx₀notT (hTeq ▸ h ▸ mem_insert_self t₁ {t₂})
  have hx₀t₂ : x₀ ≠ t₂ := fun h ↦
    hx₀notT (h ▸ (hTeq ▸ mem_insert_of_mem (mem_singleton_self t₂)))
  have hn3 : 3 ≤ n := by omega
  obtain ⟨e, he0, he1, he2⟩ := equiv_triple_to_zero_one_two hn3 hx₀t₁ hx₀t₂ htne
  have hTmap : (insert x₀ T).map e.toEmbedding = finIcc n 1 3 := by
    rw [hTeq]; ext y
    simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding, mem_finIcc]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · rw [he0]; dsimp; omega
      · rw [he1]; dsimp; omega
      · rw [he2]; dsimp; omega
    · intro hy; have : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by omega
      rcases this with hv | hv | hv
      · exact ⟨x₀, Or.inl rfl, he0.trans (Fin.ext hv.symm)⟩
      · exact ⟨t₁, Or.inr (Or.inl rfl), he1.trans (Fin.ext hv.symm)⟩
      · exact ⟨t₂, Or.inr (Or.inr rfl), he2.trans (Fin.ext hv.symm)⟩
  refine Finset.familyIsomorphic_iff.mpr ⟨e, ?_⟩
  ext G
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply,
    mem_familyH_four_two_iff_card_inter hn3]
  have hiff : (∃ F ∈ ℱ, F.map e.toEmbedding = G) ↔ G.map e.symm.toEmbedding ∈ ℱ := by
    constructor
    · rintro ⟨F, hF, rfl⟩; convert hF using 1; ext x; simp
    · exact fun hG ↦ ⟨G.map e.symm.toEmbedding, hG, by ext y; simp⟩
  rw [hiff, hmem_ℱ, card_map]
  have hinter :
      ((G.map e.symm.toEmbedding) ∩ insert x₀ T).map e.toEmbedding = G ∩ finIcc n 1 3 := by
    rw [← hTmap]; ext y
    simp only [mem_map, mem_inter, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨⟨z, hzG, hzx⟩, hx⟩, rfl⟩
      have : e.symm z = x := hzx
      exact ⟨(by rw [← this, e.apply_symm_apply] : e x = z) ▸ hzG, ⟨x, hx, rfl⟩⟩
    · rintro ⟨hyG, ⟨x, hx, rfl⟩⟩
      exact ⟨x, ⟨⟨e x, hyG, e.symm_apply_apply x⟩, hx⟩, rfl⟩
  have hc : #((G.map e.symm.toEmbedding) ∩ insert x₀ T) = #(G ∩ finIcc n 1 3) := by
    rw [← card_map e.toEmbedding, hinter]
  rw [hc]

/-! ### Lemma B: strict bound for very high diversity `(n - 3).choose 2 < ℱ.diversity` -/

private lemma case4_leftCompressed_strict {n : ℕ} (hn : 8 < n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hlc : ∀ i j : Fin n, i < j → Finset.coordShift i j ℱ = ℱ)
    (hdiv_gt : (n - 3).choose 2 < ℱ.diversity) :
    #ℱ < #(familyH n 4 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let ℱ₀ : Finset (Finset (Fin m)) := (ℱ.filter (0 ∉ ·)).image
    fun A ↦ A.preimage Fin.succ (Fin.succ_injective m).injOn
  let ℱ₁ : Finset (Finset (Fin m)) := (ℱ.filter (0 ∈ ·)).image
    fun A ↦ (A.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn
  have hpre_card : ∀ {A : Finset (Fin (m + 1))}, (0 : Fin (m + 1)) ∉ A →
      #(A.preimage Fin.succ (Fin.succ_injective m).injOn) = #A := by
    intro A h0A; rw [← card_map (Fin.succEmb m)]
    congr 1; ext x; simp only [mem_map, mem_preimage, Fin.coe_succEmb]
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hxA ↦ by
      obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ h0A (h ▸ hxA)); exact ⟨y, hxA, rfl⟩⟩
  have hcard0 : #ℱ₀ = #{A ∈ ℱ | (0 : Fin (m + 1)) ∉ A} :=
    card_image_of_injOn fun A₁ h₁ A₂ h₂ hEq ↦ by
      ext x; by_cases hx : x = 0
      · subst hx; exact iff_of_false (mem_filter.mp (mem_coe.mp h₁)).2
          (mem_filter.mp (mem_coe.mp h₂)).2
      · obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx
        simpa [mem_preimage] using Finset.ext_iff.mp hEq y
  have hcard1 : #ℱ₁ = #{A ∈ ℱ | (0 : Fin (m + 1)) ∈ A} :=
    card_image_of_injOn fun A₁ h₁ A₂ h₂ hEq ↦ by
      ext x; by_cases hx : x = 0
      · subst hx; exact iff_of_true (mem_filter.mp (mem_coe.mp h₁)).2
          (mem_filter.mp (mem_coe.mp h₂)).2
      · obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx
        simpa [mem_preimage, mem_erase, Fin.succ_ne_zero] using Finset.ext_iff.mp hEq y
  have hsum : #ℱ₀ + #ℱ₁ = #ℱ := by
    rw [hcard0, hcard1, add_comm]; exact card_filter_add_card_filter_not (s := ℱ) (0 ∈ ·)
  have hℱ₀_sz : (ℱ₀ : Set (Finset (Fin m))).Sized 4 := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨hAℱ, h0A⟩ := mem_filter.mp hA; rw [hpre_card h0A, hsz hAℱ]
  have hℱ₁_sz : (ℱ₁ : Set (Finset (Fin m))).Sized 3 := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨hAℱ, h0A⟩ := mem_filter.mp hA
    rw [hpre_card (notMem_erase 0 A), card_erase_of_mem h0A, hsz hAℱ]
  have hcross : Set.CrossIntersecting (ℱ₀ : Set (Finset (Fin m))) ℱ₁ :=
    fun A' hA' B' hB' hdisj ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
      obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
      obtain ⟨hAℱ, h0A⟩ := mem_filter.mp hA; obtain ⟨hBℱ, _⟩ := mem_filter.mp hB
      refine hint hAℱ hBℱ (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
      obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ h0A (h ▸ hxA))
      exact Finset.disjoint_left.mp hdisj (mem_preimage.mpr hxA)
        (mem_preimage.mpr (mem_erase.mpr ⟨Fin.succ_ne_zero y, hxB⟩))
  have hℱ₀_2int : (ℱ₀ : Set (Finset (Fin m))).IsTIntersecting 2 := fun A' hA' B' hB' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    obtain ⟨hAℱ, h0A⟩ := mem_filter.mp hA; obtain ⟨hBℱ, h0B⟩ := mem_filter.mp hB
    have hinter_eq : A.preimage Fin.succ (Fin.succ_injective m).injOn ∩
        B.preimage Fin.succ (Fin.succ_injective m).injOn =
        (A ∩ B).preimage Fin.succ (Fin.succ_injective m).injOn := by ext y; simp
    rw [hinter_eq, hpre_card (fun h ↦ h0A (mem_inter.mp h).1)]
    by_contra! hlt
    have hne := (not_disjoint_iff_nonempty_inter.mp (hint hAℱ hBℱ)).card_pos
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp (by omega : #(A ∩ B) = 1)
    obtain ⟨hxA, hxB⟩ := mem_inter.mp (hx_eq ▸ mem_singleton_self x)
    have hAsh : A ∈ Finset.coordShift 0 x ℱ :=
      (hlc 0 x (Fin.pos_of_ne_zero fun h ↦ h0A (h ▸ hxA))).symm ▸ hAℱ
    rcases Finset.mem_coordShift.mp hAsh with ⟨_, hfix⟩ | ⟨_, h0in, _, _⟩
    · refine hint (hfix h0A hxA) hBℱ (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_)
      rcases mem_insert.mp hz1 with rfl | hz_er
      · exact h0B hz2
      · obtain ⟨hzx, hzA⟩ := mem_erase.mp hz_er
        exact hzx (mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨hzA, hz2⟩))
    · exact h0A h0in
  have hℱ₀_gt : (m - 2).choose 2 < #ℱ₀ := by
    have h0 := diversity_le_card_avoid ℱ 0; rw [avoid_def] at h0
    rw [show m + 1 - 3 = m - 2 by omega] at hdiv_gt; omega
  have hcs_sz : (ℱ₀ᶜˢ : Set (Finset (Fin m))).Sized (m - 4) := by
    simpa [Fintype.card_fin] using hℱ₀_sz.compls
  have hcs_tint : (ℱ₀ᶜˢ : Set (Finset (Fin m))).IsTIntersecting (m - 6) := by
    intro C₁ hC₁ C₂ hC₂
    rw [mem_coe, mem_compls] at hC₁ hC₂
    have hc1 := hℱ₀_sz hC₁; have hc2 := hℱ₀_sz hC₂; have h12 := hℱ₀_2int hC₁ hC₂
    have hcu := card_union_add_card_inter C₁ᶜ C₂ᶜ
    have hunion : #(C₁ᶜ ∪ C₂ᶜ) = m - #(C₁ ∩ C₂) := by
      rw [← compl_inter, card_compl, Fintype.card_fin]
    have hsub_le : #(C₁ ∩ C₂) ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have hkat := Finset.mul_card_le_mul_card_shadow_iterate_of_isTIntersecting
    (t := m - 6) (k := m - 4) (by omega) (by omega) hcs_sz hcs_tint
  rw [show m - 6 - 1 = m - 7 by omega, show m - 4 - (m - 6) + 1 = 3 by omega, card_compls] at hkat
  have hkk := Finset.card_add_card_shadow_iterate_compls_le_choose_fin
    (a := 4) (b := 3) (by omega) hℱ₀_sz hℱ₁_sz hcross
  rw [show m - 4 - 3 = m - 7 by omega] at hkk
  have hle : #ℱ₀ ≤ #(∂^[m - 7] (ℱ₀ᶜˢ)) := by
    by_contra! hlt
    have hm4 : 4 ≤ m - 4 := by omega
    nlinarith
  have hkat_mul : (m - 7) * #ℱ₀ ≤ 3 * (#(∂^[m - 7] (ℱ₀ᶜˢ)) - #ℱ₀) := by
    have hmul_split : (m - 4) * #ℱ₀ = 3 * #ℱ₀ + (m - 7) * #ℱ₀ := by
      rw [← Nat.add_mul, show 3 + (m - 7) = m - 4 by omega]
    have hdistrib := Nat.mul_sub_left_distrib 3 #(∂^[m - 7] (ℱ₀ᶜˢ)) #ℱ₀
    omega
  obtain ⟨hid, hge_lin⟩ := katona_k4_id (by omega : 8 ≤ m)
  have hstrict_mul : (m - 7) * (m - 2).choose 2 < (m - 7) * #ℱ₀ :=
    Nat.mul_lt_mul_of_pos_left hℱ₀_gt (by omega)
  have hgap : (m - 3).choose 3 - (m - 3) < #(∂^[m - 7] (ℱ₀ᶜˢ)) - #ℱ₀ := by omega
  have hle_choose : (m - 3).choose 3 ≤ m.choose 3 := Nat.choose_le_choose 3 (by omega)
  rw [card_familyH_four_two_eq hn, show m + 1 - 1 = m by omega, show m + 1 - 4 = m - 3 by omega]
  omega

private lemma case4_coordShift_low_div_strict {n : ℕ} (hn : 8 < n) {i j : Fin n} (hij : i ≠ j)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv_gt : (n - 3).choose 2 < ℱ.diversity)
    (hdiv'_le : (Finset.coordShift i j ℱ).diversity ≤ n - 4) :
    #ℱ < #(familyH n 4 2) := by
  let ℱ' := Finset.coordShift i j ℱ
  have hch2_gt : n - 4 < (n - 3).choose 2 := by
    simpa [show n - 3 - 1 = n - 4 by omega] using choose_two_gt_pred (by omega : 4 ≤ n - 3)
  have hdiv'_eq : ℱ'.diversity = #(avoid ℱ' i) :=
    diversity_coordShift_eq_card_avoid_fst (by omega) (by omega)
  let ℱᵢ := ℱ.filter fun A ↦ i ∈ A ∧ j ∉ A
  let ℱⱼ := ℱ.filter fun A ↦ i ∉ A ∧ j ∈ A
  let ℱᵢⱼ := ℱ.filter fun A ↦ i ∈ A ∧ j ∈ A
  let ℱ₀ := ℱ.filter fun A ↦ i ∉ A ∧ j ∉ A
  have hpart_all : #ℱ = #ℱᵢ + #ℱⱼ + #ℱᵢⱼ + #ℱ₀ := by
    have h1 := card_filter_add_card_filter_not (s := ℱ) (i ∈ ·)
    have h2 := card_filter_add_card_filter_not (s := ℱ.filter (i ∈ ·)) (j ∈ ·)
    have h3 := card_filter_add_card_filter_not (s := ℱ.filter (i ∉ ·)) (j ∈ ·)
    rw [show (ℱ.filter (i ∈ ·)).filter (j ∉ ·) = ℱᵢ by ext; simp only [mem_filter, ℱᵢ]; tauto,
      show (ℱ.filter (i ∈ ·)).filter (j ∈ ·) = ℱᵢⱼ by ext; simp only [mem_filter, ℱᵢⱼ]; tauto] at h2
    rw [show (ℱ.filter (i ∉ ·)).filter (j ∈ ·) = ℱⱼ by ext; simp only [mem_filter, ℱⱼ]; tauto,
      show (ℱ.filter (i ∉ ·)).filter (j ∉ ·) = ℱ₀ by ext; simp only [mem_filter, ℱ₀]; tauto] at h3
    omega
  have h0_le : #ℱ₀ ≤ n - 4 := by
    have hsub : ℱ₀ ⊆ avoid ℱ' i := fun A hA ↦ by
      obtain ⟨hAℱ, hiA, hjA⟩ := mem_filter.mp hA
      exact mem_avoid.mpr ⟨Finset.mem_coordShift.mpr (Or.inl ⟨hAℱ, fun _ h ↦ (hjA h).elim⟩), hiA⟩
    exact ((card_le_card hsub).trans_eq hdiv'_eq.symm).trans hdiv'_le
  set Y : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hYcard : #Y = n - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
  let 𝒜₁ := ℱᵢ.image (·.erase i); let ℬ₁ := ℱⱼ.image (·.erase j)
  have h𝒜₁_card : #𝒜₁ = #ℱᵢ := card_image_of_injOn fun A₁ h₁ A₂ h₂ hEq ↦ by
    rw [← insert_erase (mem_filter.mp (mem_coe.mp h₁)).2.1,
      ← insert_erase (mem_filter.mp (mem_coe.mp h₂)).2.1, hEq]
  have hℬ₁_card : #ℬ₁ = #ℱⱼ := card_image_of_injOn fun B₁ h₁ B₂ h₂ hEq ↦ by
    rw [← insert_erase (mem_filter.mp (mem_coe.mp h₁)).2.2,
      ← insert_erase (mem_filter.mp (mem_coe.mp h₂)).2.2, hEq]
  have h𝒜₁_sub : 𝒜₁ ⊆ Y.powersetCard 3 := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'; obtain ⟨hAℱ, hiA, hjA⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
      ⟨subset_univ _, notMem_erase i A⟩, mt mem_of_mem_erase hjA⟩,
      by rw [card_erase_of_mem hiA, hsz hAℱ]⟩
  have hℬ₁_sub : ℬ₁ ⊆ Y.powersetCard 3 := fun B' hB' ↦ by
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'; obtain ⟨hBℱ, hiB, hjB⟩ := mem_filter.mp hB
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
      ⟨subset_univ _, mt mem_of_mem_erase hiB⟩, notMem_erase j B⟩,
      by rw [card_erase_of_mem hjB, hsz hBℱ]⟩
  have hcross₁ : Set.CrossIntersecting (𝒜₁ : Set (Finset (Fin n))) ℬ₁ :=
    fun A' hA' B' hB' hdisj ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
      obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
      obtain ⟨hAℱ, _, hjA⟩ := mem_filter.mp hA; obtain ⟨hBℱ, hiB, _⟩ := mem_filter.mp hB
      refine hint hAℱ hBℱ (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
      exact Finset.disjoint_left.mp hdisj
        (mem_erase.mpr ⟨fun h ↦ hiB (h ▸ hxB), hxA⟩) (mem_erase.mpr ⟨fun h ↦ hjA (h ▸ hxA), hxB⟩)
  have hmin_le : min #ℱᵢ #ℱⱼ ≤ (n - 3).choose 2 := by
    have h := min_card_le_choose_pred_on (r := 3) (by omega) (by rw [hYcard]; omega)
      h𝒜₁_sub hℬ₁_sub hcross₁
    rwa [h𝒜₁_card, hℬ₁_card, hYcard, show n - 2 - 1 = n - 3 by omega] at h
  have hdiv_j : ℱ.diversity ≤ #ℱᵢ + #ℱ₀ := by
    have h1 := diversity_le_card_avoid ℱ j; rw [avoid_def] at h1
    have hp := card_filter_add_card_filter_not (s := ℱ.filter (j ∉ ·)) (i ∈ ·)
    rw [show (ℱ.filter (j ∉ ·)).filter (i ∈ ·) = ℱᵢ by ext; simp only [mem_filter, ℱᵢ]; tauto,
      show (ℱ.filter (j ∉ ·)).filter (i ∉ ·) = ℱ₀ by ext; simp only [mem_filter, ℱ₀]; tauto] at hp
    omega
  have hdiv_i : ℱ.diversity ≤ #ℱⱼ + #ℱ₀ := by
    have h1 := diversity_le_card_avoid ℱ i; rw [avoid_def] at h1
    have hp := card_filter_add_card_filter_not (s := ℱ.filter (i ∉ ·)) (j ∈ ·)
    rw [show (ℱ.filter (i ∉ ·)).filter (j ∈ ·) = ℱⱼ by ext; simp only [mem_filter, ℱⱼ]; tauto,
      show (ℱ.filter (i ∉ ·)).filter (j ∉ ·) = ℱ₀ by ext; simp only [mem_filter, ℱ₀]; tauto] at hp
    omega
  rcases ℱ₀.eq_empty_or_nonempty with h0empty | h0ne
  · exfalso
    have h0z : #ℱ₀ = 0 := card_eq_zero.mpr h0empty
    have : (n - 3).choose 2 < min #ℱᵢ #ℱⱼ := lt_min (by omega) (by omega)
    omega
  · let 𝒜₂ := ℱᵢⱼ.image fun A ↦ (A.erase i).erase j
    have h𝒜₂_card : #𝒜₂ = #ℱᵢⱼ := card_image_of_injOn fun A₁ h₁ A₂ h₂ hEq ↦ by
      obtain ⟨_, hi₁, hj₁⟩ := mem_filter.mp (mem_coe.mp h₁)
      obtain ⟨_, hi₂, hj₂⟩ := mem_filter.mp (mem_coe.mp h₂)
      simpa only [insert_erase (mem_erase.mpr ⟨hij.symm, hj₁⟩), insert_erase hi₁,
        insert_erase (mem_erase.mpr ⟨hij.symm, hj₂⟩), insert_erase hi₂] using
        congrArg (fun S ↦ insert i (insert j S)) hEq
    have h𝒜₂_sub : 𝒜₂ ⊆ Y.powersetCard 2 := fun A' hA' ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'; obtain ⟨hAℱ, hiA, hjA⟩ := mem_filter.mp hA
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
        ⟨subset_univ _, mt mem_of_mem_erase (notMem_erase i A)⟩, notMem_erase j _⟩,
        by rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hjA⟩), card_erase_of_mem hiA, hsz hAℱ]⟩
    have hℱ₀_sub : ℱ₀ ⊆ Y.powersetCard 4 := fun A hA ↦ by
      obtain ⟨hAℱ, hiA, hjA⟩ := mem_filter.mp hA
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
        ⟨subset_univ _, hiA⟩, hjA⟩, hsz hAℱ⟩
    have hcross₂ : Set.CrossIntersecting (𝒜₂ : Set (Finset (Fin n))) ℱ₀ :=
      fun A' hA' B hB hdisj ↦ by
        obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
        obtain ⟨hAℱ, _, _⟩ := mem_filter.mp hA
        obtain ⟨hBℱ, hiB, hjB⟩ := mem_filter.mp (mem_coe.mp hB)
        refine hint hAℱ hBℱ (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
        exact Finset.disjoint_left.mp hdisj
          (mem_erase.mpr ⟨fun h ↦ hjB (h ▸ hxB), mem_erase.mpr ⟨fun h ↦ hiB (h ▸ hxB), hxA⟩⟩) hxB
    set K : ℕ := n - 6
    have hK_eq : #Y - 4 = K := by rw [hYcard]; omega
    obtain ⟨x, hx_ge, hx_eq⟩ := Ring.exists_choose_real_eq (r := K) (by omega : 1 ≤ K)
      (Nat.cast_nonneg #ℱ₀)
    have hx_ge_K : (K : ℝ) ≤ x := by
      by_contra! hlt
      have h1 := Ring.strictMonoOn_choose_real (r := K) (by omega) hx_ge
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : K - 1 ≤ K) :
          ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ))) hlt
      dsimp only at h1; rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, hx_eq] at h1
      have : (1 : ℝ) ≤ #ℱ₀ := by exact_mod_cast h0ne.card_pos
      linarith
    have hch4_gt : n - 4 < (n - 4).choose 2 := by
      have h := two_mul_choose_two (n - 4)
      have ha : 5 ≤ n - 4 := by omega
      have hb : 4 ≤ n - 4 - 1 := by omega
      nlinarith
    have h0_lt_chK : #ℱ₀ < (n - 4).choose K := by
      have hsym : (n - 4).choose K = (n - 4).choose 2 := by
        rw [← Nat.choose_symm (by omega : 2 ≤ n - 4), show n - 4 - 2 = K by omega]
      omega
    have hx_lt_top : x < ((K + 2 : ℕ) : ℝ) := by
      by_contra! hge
      have hK2 : K + 2 = n - 4 := by omega
      have h1 := Ring.strictMonoOn_choose_real (r := K) (by omega)
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : K - 1 ≤ K + 2) :
          ((K - 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ))) hx_ge
      have hltR : (#ℱ₀ : ℝ) < ((n - 4).choose K : ℝ) := by exact_mod_cast h0_lt_chK
      rcases eq_or_lt_of_le hge with rfl | hlt
      · rw [Ring.choose_natCast, hK2] at hx_eq; linarith
      · have h2 := h1 hlt; dsimp only at h2; rw [Ring.choose_natCast, hK2, hx_eq] at h2; linarith
    have hlov := Finset.lovasz_crossIntersecting_of_le (a := 2) (b := 4) (x := x)
      (by omega) (by rw [hYcard]; omega) h𝒜₂_sub hℱ₀_sub hcross₂
      (by rw [hK_eq]; exact hx_ge_K) (by rw [hK_eq]; exact hx_eq)
    rw [hYcard, show n - 2 - 4 = K by omega] at hlov
    have hlt_ch := choose_real_lt_choose_real_two (by omega : 3 ≤ K) hx_ge_K hx_lt_top
    have hij0_lt : #ℱᵢⱼ + #ℱ₀ < (n - 2).choose 2 := by
      have hreal : (#𝒜₂ : ℝ) + (#ℱ₀ : ℝ) < ((n - 2).choose 2 : ℝ) := by linarith
      rw [← h𝒜₂_card]; exact_mod_cast hreal
    have hpas3 : (n - 3).choose 2 = (n - 4) + (n - 4).choose 2 := by
      have hp := Nat.choose_succ_succ (n - 4) 1
      rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 4 + 1 = n - 3 by omega,
        Nat.choose_one_right] at hp
    have hℱᵢ_ge : n - 4 ≤ #ℱᵢ := by omega
    have hℱⱼ_ge : n - 4 ≤ #ℱⱼ := by omega
    have hstep : ∀ {𝒮 𝒯 : Finset (Finset (Fin n))},
        𝒮 ⊆ Y.powersetCard 3 → 𝒯 ⊆ Y.powersetCard 3 →
        Set.CrossIntersecting (𝒮 : Set (Finset (Fin n))) 𝒯 →
        n - 4 ≤ #𝒯 → #𝒯 ≤ (n - 3).choose 2 →
        #𝒮 + #𝒯 ≤ (n - 2).choose 3 - (n - 4).choose 3 + (n - 4) := fun h𝒮 h𝒯 hcr hlo hhi ↦ by
      have hkz := (Finset.card_add_card_le_choose_sub_add_of_crossIntersecting
        (a := 3) (b := 3) (j := 2) (by omega) (by omega) (by rw [hYcard]; omega)
        (by omega) (by omega) h𝒮 h𝒯 hcr
        (by rw [hYcard, show n - 2 - 2 = n - 4 by omega, show 3 - 2 = 1 by rfl,
          Nat.choose_one_right]; exact hlo)
        (fun _ ↦ by
          rw [hYcard, show 3 + 1 - 3 = 1 by rfl, show n - 2 - 1 = n - 3 by omega]
          exact hhi)).1
      rwa [hYcard, show n - 2 - 2 = n - 4 by omega, show 3 - 2 = 1 by rfl,
        Nat.choose_one_right] at hkz
    have hsum_ij : #ℱᵢ + #ℱⱼ ≤ (n - 2).choose 3 - (n - 4).choose 3 + (n - 4) := by
      rcases le_total #ℱᵢ #ℱⱼ with hle | hle
      · have h := hstep hℬ₁_sub h𝒜₁_sub hcross₁.symm (h𝒜₁_card ▸ hℱᵢ_ge)
          (h𝒜₁_card ▸ hmin_le.trans_eq' (min_eq_left hle))
        rw [h𝒜₁_card, hℬ₁_card] at h; omega
      · have h := hstep h𝒜₁_sub hℬ₁_sub hcross₁ (hℬ₁_card ▸ hℱⱼ_ge)
          (hℬ₁_card ▸ hmin_le.trans_eq' (min_eq_right hle))
        rw [h𝒜₁_card, hℬ₁_card] at h; omega
    have hpas_n1 : (n - 1).choose 3 = (n - 2).choose 2 + (n - 2).choose 3 := by
      have hp := Nat.choose_succ_succ (n - 2) 2
      rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 2 + 1 = n - 1 by omega] at hp
    have h4le : (n - 4).choose 3 ≤ (n - 2).choose 3 := Nat.choose_le_choose 3 (by omega)
    rw [card_familyH_four_two_eq hn]
    omega

private lemma case4_high_diversity_strict {n : ℕ} (hn : 8 < n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv_gt : (n - 3).choose 2 < ℱ.diversity) :
    #ℱ < #(familyH n 4 2) := by
  set w : ℕ := ∑ A ∈ ℱ, ∑ x ∈ A, x.val
  have hw : (∑ A ∈ ℱ, ∑ x ∈ A, x.val) = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ with
  | ind w ih =>
    by_cases hlc : ∀ i j : Fin n, i < j → Finset.coordShift i j ℱ = ℱ
    · exact case4_leftCompressed_strict hn hsz hint hlc hdiv_gt
    · push Not at hlc
      obtain ⟨i, j, hij, hne⟩ := hlc
      let ℱ' := Finset.coordShift i j ℱ
      have hlt_w : (∑ A ∈ ℱ', ∑ x ∈ A, x.val) < w := hw ▸ coordSum_coordShift_lt hij hne
      have hsz' : (ℱ' : Set (Finset (Fin n))).Sized 4 := hsz.coordShift
      have hint' : (ℱ' : Set (Finset (Fin n))).Intersecting := hint.coordShift hij.ne
      by_cases hdiv' : (n - 3).choose 2 < ℱ'.diversity
      · have hcard := ih _ hlt_w hsz' hint' hdiv' rfl
        rwa [Finset.card_coordShift] at hcard
      · have hdiv'_hi : ℱ'.diversity ≤ (n - 3).choose 2 := Nat.le_of_not_gt hdiv'
        by_cases hlow : ℱ'.diversity ≤ n - 4
        · exact case4_coordShift_low_div_strict hn hij.ne hsz hint hdiv_gt hlow
        · have hmid := case4_mid_diversity hn hsz' hint' (Nat.lt_of_not_ge hlow) hdiv'_hi
          rw [Finset.card_coordShift] at hmid
          refine lt_of_le_of_ne hmid.1 fun hEq ↦ ?_
          have hIso : Finset.FamilyIsomorphic ℱ' (familyH n 4 2) := hmid.2 hEq
          obtain ⟨e, he⟩ := Finset.familyIsomorphic_iff.mp hIso
          set T : Finset (Fin n) := (finIcc n 1 3).map e.symm.toEmbedding
          have hTcard : #T = 3 := by rw [card_map, card_finIcc (by omega) (by omega) (by omega)]
          have hmem' : ∀ A : Finset (Fin n), A ∈ ℱ' ↔ #A = 4 ∧ 2 ≤ #(A ∩ T) := by
            intro A
            have h1 : A ∈ ℱ' ↔ A.map e.toEmbedding ∈ familyH n 4 2 := by
              rw [← he, mem_map]
              exact ⟨fun hA ↦ ⟨A, hA, rfl⟩,
                fun ⟨B, hB, hBA⟩ ↦ (e.finsetCongr.injective hBA) ▸ hB⟩
            rw [h1, mem_familyH_four_two_iff_card_inter (by omega), card_map]
            have hinter : (A.map e.toEmbedding) ∩ finIcc n 1 3 = (A ∩ T).map e.toEmbedding := by
              ext y; simp only [mem_inter, mem_map, Equiv.coe_toEmbedding, T]
              constructor
              · rintro ⟨⟨x, hxA, rfl⟩, hy⟩
                exact ⟨x, ⟨hxA, ⟨e x, hy, e.symm_apply_apply x⟩⟩, rfl⟩
              · rintro ⟨x, ⟨hxA, ⟨z, hz, hzx⟩⟩, rfl⟩
                exact ⟨⟨x, hxA, rfl⟩, (by rw [← hzx, e.apply_symm_apply] : e x = z) ▸ hz⟩
            rw [hinter, card_map]
          have hdiv'_i : #(avoid ℱ' i) = (n - 3).choose 2 := by
            have hd1 : ℱ'.diversity = #(avoid ℱ' i) := diversity_coordShift_eq_card_avoid_fst
              (by omega) (by change ℱ'.diversity < ℱ.diversity; omega)
            have hd2 : ℱ'.diversity = (familyH n 4 2).diversity :=
              familyIsomorphic_diversity_eq hIso
            rw [diversity_familyH_eq_avoid_zero (by omega) (by omega) (by omega),
              card_avoid_familyH (by omega) (by omega) (by omega),
              show n - 2 - 1 = n - 3 by omega, show 4 - 2 = 2 by rfl] at hd2
            omega
          -- Show `i ∈ T`
          have hiT : i ∈ T := by
            by_contra hi_not
            obtain ⟨t₃, ht₃T⟩ := card_pos.mp (by omega : 0 < #T)
            set S := T.erase t₃
            have hScard : #S = 2 := by rw [card_erase_of_mem ht₃T, hTcard]
            have hSsub : S ⊆ Finset.univ.erase i := fun x hx ↦
              mem_erase.mpr ⟨fun h ↦ hi_not (h ▸ mem_of_mem_erase hx), mem_univ x⟩
            set R := (Finset.univ.erase i) \ S
            have hRcard : #R = n - 3 := by
              rw [card_sdiff_of_subset hSsub, card_erase_of_mem (mem_univ i), card_univ,
                Fintype.card_fin, hScard]; omega
            let U₁ := (R.powersetCard 2).image (S ∪ ·)
            have hU₁sub : U₁ ⊆ avoid ℱ' i := fun A hA ↦ by
              obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
              obtain ⟨hBR, hBc⟩ := mem_powersetCard.mp hB
              have hd : Disjoint S B := disjoint_sdiff.mono_right hBR
              refine mem_avoid.mpr ⟨(hmem' _).mpr ⟨by rw [card_union_of_disjoint hd, hScard, hBc],
                hScard ▸ card_le_card (subset_inter subset_union_left (erase_subset t₃ T))⟩,
                fun hiU ↦ ?_⟩
              rcases mem_union.mp hiU with hiS | hiB
              · exact (mem_erase.mp (hSsub hiS)).1 rfl
              · exact (mem_erase.mp (mem_sdiff.mp (hBR hiB)).1).1 rfl
            have hU₁card : #U₁ = (n - 3).choose 2 := by
              rw [card_image_of_injOn, card_powersetCard, hRcard]
              intro B₁ h₁ B₂ h₂ hEq'
              have hd1 := disjoint_sdiff.mono_right (mem_powersetCard.mp (mem_coe.mp h₁)).1
              have hd2 := disjoint_sdiff.mono_right (mem_powersetCard.mp (mem_coe.mp h₂)).1
              simpa [union_sdiff_cancel_left hd1, union_sdiff_cancel_left hd2] using
                congrArg (· \ S) hEq'
            obtain ⟨t₁, t₂, ht12, hSeq⟩ := card_eq_two.mp hScard
            have ht₁T : t₁ ∈ T := mem_of_mem_erase (hSeq ▸ mem_insert_self t₁ {t₂})
            have ht₂T : t₂ ∈ T :=
              mem_of_mem_erase (hSeq ▸ mem_insert_of_mem (mem_singleton_self t₂))
            have ht₁t₃ : t₁ ≠ t₃ := (mem_erase.mp (hSeq ▸ mem_insert_self t₁ {t₂})).1
            have ht₂t₃ : t₂ ≠ t₃ :=
              (mem_erase.mp (hSeq ▸ mem_insert_of_mem (mem_singleton_self t₂))).1
            have hWcard : 2 ≤ #((Finset.univ.erase i) \ T) := by
              rw [card_sdiff_of_subset (fun x hx ↦ mem_erase.mpr ⟨by rintro rfl; exact hi_not hx,
                mem_univ x⟩), card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hTcard]
              omega
            obtain ⟨P, hPW, hPcard⟩ := exists_subset_card_eq hWcard
            have hdisjTP : Disjoint T P := disjoint_sdiff.mono_right hPW
            let A₀ := insert t₁ (insert t₃ P)
            have hA₀_in : A₀ ∈ avoid ℱ' i := by
              refine mem_avoid.mpr ⟨(hmem' A₀).mpr ⟨?_, ?_⟩, ?_⟩
              · rw [card_insert_of_notMem (by simp [ht₁t₃, Finset.disjoint_left.mp hdisjTP ht₁T]),
                  card_insert_of_notMem (Finset.disjoint_left.mp hdisjTP ht₃T), hPcard]
              · have hsub : ({t₁, t₃} : Finset (Fin n)) ⊆ A₀ ∩ T := fun x hx ↦ by
                  rcases mem_insert.mp hx with rfl | hx
                  · exact mem_inter.mpr ⟨mem_insert_self _ _, ht₁T⟩
                  · rw [mem_singleton.mp hx]
                    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), ht₃T⟩
                exact (card_pair ht₁t₃) ▸ card_le_card hsub
              · simp only [A₀, mem_insert, not_or]
                exact ⟨fun h ↦ hi_not (h ▸ ht₁T), fun h ↦ hi_not (h ▸ ht₃T),
                  fun h ↦ (mem_erase.mp (mem_sdiff.mp (hPW h)).1).1 rfl⟩
            have hA₀_not : A₀ ∉ U₁ := fun hmem ↦ by
              obtain ⟨B, _, hEq'⟩ := mem_image.mp hmem
              have ht₂A₀ : t₂ ∈ A₀ := hEq' ▸ mem_union_left B
                (hSeq ▸ mem_insert_of_mem (mem_singleton_self t₂))
              rcases mem_insert.mp ht₂A₀ with h | h
              · exact ht12.symm h
              · rcases mem_insert.mp h with h | h
                · exact ht₂t₃ h
                · exact Finset.disjoint_left.mp hdisjTP ht₂T h
            have hlt := card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hU₁sub, fun h ↦ hA₀_not (h ▸ hA₀_in)⟩)
            omega
          -- Split on `j ∈ T` vs `j ∉ T`
          by_cases hjT : j ∈ T
          · have hsub : ℱ' ⊆ ℱ := fun A hA ↦ by
              rcases Finset.mem_coordShift.mp hA with ⟨hAℱ, _⟩ | ⟨_, hiA, hjA, _⟩
              · exact hAℱ
              · let B := insert j (A.erase i)
                have hB_card : #B = 4 := by
                  rw [card_insert_of_notMem (mt mem_of_mem_erase hjA),
                    card_erase_of_mem hiA, ((hmem' A).mp hA).1]
                have hB_inter : #(B ∩ T) = #(A ∩ T) := by
                  have h1 : B ∩ T = insert j ((A ∩ T).erase i) := by
                    ext x; simp only [B, mem_inter, mem_insert, mem_erase]
                    constructor
                    · rintro ⟨h1, h2⟩; exact h1.imp id (fun ⟨a, b⟩ ↦ ⟨a, b, h2⟩)
                    · rintro (rfl | ⟨a, b, c⟩)
                      · exact ⟨Or.inl rfl, hjT⟩
                      · exact ⟨Or.inr ⟨a, b⟩, c⟩
                  rw [h1, card_insert_of_notMem (fun h ↦ hjA (mem_inter.mp (mem_of_mem_erase h)).1),
                    card_erase_of_mem (mem_inter.mpr ⟨hiA, hiT⟩)]
                  have := card_pos.mpr ⟨i, mem_inter.mpr ⟨hiA, hiT⟩⟩; omega
                have hBmem : B ∈ ℱ' := (hmem' B).mpr ⟨hB_card, hB_inter ▸ ((hmem' A).mp hA).2⟩
                have hiB : i ∉ B := by simp [B, hij.ne]
                rcases Finset.mem_coordShift.mp hBmem with ⟨_, hfix⟩ | ⟨_, hiB', _, _⟩
                · have hA' := hfix hiB (mem_insert_self j _)
                  have hBj : insert i (B.erase j) = A := by
                    dsimp only [B]
                    rw [erase_insert (mt mem_of_mem_erase hjA), insert_erase hiA]
                  rwa [hBj] at hA'
                · exact (hiB hiB').elim
            have hℱeq : ℱ' = ℱ := eq_of_subset_of_card_le hsub (by rw [Finset.card_coordShift])
            rw [hℱeq] at hdiv'_hi; omega
          · set T' := T.erase i
            have hT'card : #T' = 2 := by rw [card_erase_of_mem hiT, hTcard]
            obtain ⟨b, c, hbc, hT'eq⟩ := card_eq_two.mp hT'card
            have hhit : ∀ A ∈ ℱ, b ∈ A ∨ c ∈ A := fun A hA ↦ by
              have hne_inter : ∀ X : Finset (Fin n), 2 ≤ #(X ∩ T) → (X ∩ T').Nonempty := by
                intro X hX
                have hsub : X ∩ T ⊆ insert i (X ∩ T') := fun x hx ↦ by
                  obtain ⟨hxX, hxT⟩ := mem_inter.mp hx
                  by_cases hxi : x = i
                  · exact hxi ▸ mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_inter.mpr ⟨hxX, mem_erase.mpr ⟨hxi, hxT⟩⟩)
                have := (card_le_card hsub).trans (card_insert_le i (X ∩ T'))
                exact card_pos.mp (by omega)
              have hget : (A ∩ T').Nonempty → b ∈ A ∨ c ∈ A := fun ⟨x, hx⟩ ↦ by
                obtain ⟨hxA, hxT'⟩ := mem_inter.mp hx
                rw [hT'eq, mem_insert, mem_singleton] at hxT'
                rcases hxT' with rfl | rfl
                · exact Or.inl hxA
                · exact Or.inr hxA
              by_cases hA' : A ∈ ℱ'
              · exact hget (hne_inter A ((hmem' A).mp hA').2)
              · have hcond : i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ := by
                  by_contra hnot; apply hA'
                  exact Finset.mem_coordShift.mpr (Or.inl ⟨hA, fun hiA hjA ↦
                    by_contra fun hni ↦ hnot ⟨hiA, hjA, hni⟩⟩)
                obtain ⟨hiA, hjA, hni⟩ := hcond
                let A' := insert i (A.erase j)
                have hA'eq : insert j (A'.erase i) = A := by
                  dsimp only [A']
                  rw [erase_insert (mt mem_of_mem_erase hiA), insert_erase hjA]
                have hA'mem : A' ∈ ℱ' := Finset.mem_coordShift.mpr
                  (Or.inr ⟨hni, mem_insert_self i _, by simp [A', hij.ne.symm], by rwa [hA'eq]⟩)
                obtain ⟨x, hx⟩ := hne_inter A' ((hmem' A').mp hA'mem).2
                obtain ⟨hxA', hxT'⟩ := mem_inter.mp hx
                have hxA : x ∈ A := (mem_insert.mp hxA').resolve_left (mem_erase.mp hxT').1 |>
                  mem_of_mem_erase
                exact hget ⟨x, mem_inter.mpr ⟨hxA, hxT'⟩⟩
            set Y := (Finset.univ.erase b).erase c
            have hYcard : #Y = n - 2 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, mem_univ c⟩),
                card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]; omega
            let 𝒜' := (avoid ℱ c).image (·.erase b); let ℬ' := (avoid ℱ b).image (·.erase c)
            have hAc : #𝒜' = #(avoid ℱ c) := card_image_of_injOn fun A₁ h₁ A₂ h₂ hEq' ↦ by
              obtain ⟨hA₁, hc₁⟩ := mem_avoid.mp (mem_coe.mp h₁)
              obtain ⟨hA₂, hc₂⟩ := mem_avoid.mp (mem_coe.mp h₂)
              rw [← insert_erase ((hhit A₁ hA₁).resolve_right hc₁),
                ← insert_erase ((hhit A₂ hA₂).resolve_right hc₂), hEq']
            have hBc : #ℬ' = #(avoid ℱ b) := card_image_of_injOn fun B₁ h₁ B₂ h₂ hEq' ↦ by
              obtain ⟨hB₁, hb₁⟩ := mem_avoid.mp (mem_coe.mp h₁)
              obtain ⟨hB₂, hb₂⟩ := mem_avoid.mp (mem_coe.mp h₂)
              rw [← insert_erase ((hhit B₁ hB₁).resolve_left hb₁),
                ← insert_erase ((hhit B₂ hB₂).resolve_left hb₂), hEq']
            have hAsub : 𝒜' ⊆ Y.powersetCard 3 := fun A' hA' ↦ by
              obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'; obtain ⟨hAℱ, hcA⟩ := mem_avoid.mp hA
              exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
                ⟨subset_univ _, notMem_erase b A⟩, mt mem_of_mem_erase hcA⟩,
                by rw [card_erase_of_mem ((hhit A hAℱ).resolve_right hcA), hsz hAℱ]⟩
            have hBsub : ℬ' ⊆ Y.powersetCard 3 := fun B' hB' ↦ by
              obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'; obtain ⟨hBℱ, hbB⟩ := mem_avoid.mp hB
              exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
                ⟨subset_univ _, mt mem_of_mem_erase hbB⟩, notMem_erase c B⟩,
                by rw [card_erase_of_mem ((hhit B hBℱ).resolve_left hbB), hsz hBℱ]⟩
            have hcr : Set.CrossIntersecting (𝒜' : Set (Finset (Fin n))) ℬ' :=
              fun A' hA' B' hB' hdisj ↦ by
                obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
                obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
                obtain ⟨hAℱ, hcA⟩ := mem_avoid.mp hA; obtain ⟨hBℱ, hbB⟩ := mem_avoid.mp hB
                refine hint hAℱ hBℱ (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
                exact Finset.disjoint_left.mp hdisj
                  (mem_erase.mpr ⟨fun h ↦ hbB (h ▸ hxB), hxA⟩)
                  (mem_erase.mpr ⟨fun h ↦ hcA (h ▸ hxA), hxB⟩)
            have hmin := min_card_le_choose_pred_on (r := 3) (by omega) (by rw [hYcard]; omega)
              hAsub hBsub hcr
            rw [hAc, hBc, hYcard, show n - 2 - 1 = n - 3 by omega, show 3 - 1 = 2 by rfl] at hmin
            have h1 := diversity_le_card_avoid ℱ c; have h2 := diversity_le_card_avoid ℱ b
            have : (n - 3).choose 2 < min #(avoid ℱ c) #(avoid ℱ b) :=
              lt_min (by omega) (by omega)
            omega

@[expose] public section

/-! ### Non-isomorphism and verified erratum counterexample -/

/-- For every `n ≥ 9`, the family `ℋ_2` is isomorphic to neither `ℰ_{n - 4}` nor `𝒥_2`,
because its diversity `(n - 3).choose 2` strictly exceeds both `n - 4` and `2`. -/
lemma familyH_four_two_not_iso_familyE_or_familyJ {n : ℕ} (hn : 8 < n) :
    ¬ Finset.FamilyIsomorphic (familyH n 4 2) (familyE n 4 (n - 4)) ∧
    ¬ Finset.FamilyIsomorphic (familyH n 4 2) (familyJ n 4 2) := by
  have hdH2 : (familyH n 4 2).diversity = (n - 3).choose 2 := by
    rw [diversity_familyH_eq_avoid_zero (by omega) (by omega) (by omega),
      card_avoid_familyH (by omega) (by omega) (by omega),
      show n - 2 - 1 = n - 3 by omega, show 4 - 2 = 2 by rfl]
  have hdE : (familyE n 4 (n - 4)).diversity = n - 4 := by
    rw [familyE_top_eq_familyH (by omega) (by omega),
      diversity_familyH_eq_avoid_zero (by omega) (by omega) (by omega),
      card_avoid_familyH (by omega) (by omega) (by omega),
      show n - 3 - 1 = n - 4 by omega, show 4 - 3 = 1 by rfl, Nat.choose_one_right]
  have hdJ : (familyJ n 4 2).diversity = 2 :=
    diversity_familyJ (by omega) (by omega) (by omega) (by omega)
  have hgt : n - 4 < (n - 3).choose 2 := by
    simpa [show n - 3 - 1 = n - 4 by omega] using choose_two_gt_pred (by omega : 4 ≤ n - 3)
  constructor
  · intro hIso; have := familyIsomorphic_diversity_eq hIso; rw [hdH2, hdE] at this; omega
  · intro hIso; have := familyIsomorphic_diversity_eq hIso; rw [hdH2, hdJ] at this; omega

/-- Verified erratum counterexample on `Fin 9` for Theorem 1.4: for
`k = 4, t = 3`, `ℱ = ℋ_2` satisfies every hypothesis of Theorem 1.4 and attains equality
`#ℱ = #ℱ'`, yet `ℱ` is isomorphic to neither `ℰ_5` nor `𝒥_2`. -/
theorem thm1_4_k4_erratum_counterexample :
    let ℱ : Finset (Finset (Fin 9)) := familyH 9 4 2
    let ℳ : Finset (Finset (Fin 9)) :=
      {{(1 : Fin 9), 2, 3, 4}, {(1 : Fin 9), 2, 3, 5}}
    let ℱ' : Finset (Finset (Fin 9)) := maxIntersectingWithAvoid 9 4 ℳ
    (ℱ : Set (Finset (Fin 9))).Sized 4 ∧
    (ℱ : Set (Finset (Fin 9))).Intersecting ∧
    ℱ.diversity = #(avoid ℱ ⟨0, by decide⟩) ∧
    ℳ ⊆ avoid ℱ ⟨0, by decide⟩ ∧
    IsMinimalCommonInter 9 ℳ ∧
    #(commonInter 9 ℳ) = 3 ∧
    #ℱ = #ℱ' ∧
    ¬ Finset.FamilyIsomorphic ℱ (familyE 9 4 5) ∧
    ¬ Finset.FamilyIsomorphic ℱ (familyJ 9 4 2) := by
  intro ℱ ℳ ℱ'
  have hnot_iso := familyH_four_two_not_iso_familyE_or_familyJ (n := 9) (by omega)
  have hci : commonInter 9 ℳ = {(1 : Fin 9), 2, 3} := by
    ext x; fin_cases x <;> simp [ℳ, commonInter_def]
  have hmin : IsMinimalCommonInter 9 ℳ := by
    rw [isMinimalCommonInter_iff]; intro M hM
    have hM' : M = {(1 : Fin 9), 2, 3, 4} ∨ M = {(1 : Fin 9), 2, 3, 5} := by simpa [ℳ] using hM
    rw [hci]
    rcases hM' with rfl | rfl
    · have her : ℳ.erase {(1 : Fin 9), 2, 3, 4} = {{(1 : Fin 9), 2, 3, 5}} := by decide
      rw [her, commonInter_singleton]; decide
    · have her : ℳ.erase {(1 : Fin 9), 2, 3, 5} = {{(1 : Fin 9), 2, 3, 4}} := by decide
      rw [her, commonInter_singleton]; decide
  have hℳsub : ℳ ⊆ avoid ℱ ⟨0, by decide⟩ := by
    intro M hM
    have hM' : M = {(1 : Fin 9), 2, 3, 4} ∨ M = {(1 : Fin 9), 2, 3, 5} := by simpa [ℳ] using hM
    rw [avoid_familyH (by decide)]
    rcases hM' with rfl | rfl <;>
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by decide⟩, ?_⟩
    · intro x hx; fin_cases x <;> simp_all
    · intro x hx; rw [mem_finIcc] at hx; fin_cases x <;> simp_all
    · intro x hx; fin_cases x <;> simp_all
    · intro x hx; rw [mem_finIcc] at hx; fin_cases x <;> simp_all
  have hcard_eq : #ℱ = #ℱ' := by
    let e : Fin 9 ≃ Fin 9 := Equiv.swap (1 : Fin 9) 4
    have he0 : e ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hmap : ℳ.map e.finsetCongr.toEmbedding = {intervalI 9 4 1, intervalI 9 4 2} := by
      have hI1 : intervalI 9 4 1 = {(1 : Fin 9), 2, 3, 4} := by
        ext x; rw [intervalI_def, mem_finIcc]; fin_cases x <;> decide
      have hI2 : intervalI 9 4 2 = {(2 : Fin 9), 3, 4, 5} := by
        ext x; rw [intervalI_def, mem_finIcc]; fin_cases x <;> decide
      have hm1 : ({(1 : Fin 9), 2, 3, 4} : Finset (Fin 9)).map e.toEmbedding =
          {(1 : Fin 9), 2, 3, 4} := by
        ext x; simp only [mem_map, Equiv.coe_toEmbedding]; fin_cases x <;> decide
      have hm2 : ({(1 : Fin 9), 2, 3, 5} : Finset (Fin 9)).map e.toEmbedding =
          {(2 : Fin 9), 3, 4, 5} := by
        ext x; simp only [mem_map, Equiv.coe_toEmbedding]; fin_cases x <;> decide
      rw [hI1, hI2]; ext X
      simp only [ℳ, mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding,
        Equiv.finsetCongr_apply]
      constructor
      · rintro ⟨_, rfl | rfl, rfl⟩
        · exact Or.inl hm1
        · exact Or.inr hm2
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, hm1⟩
        · exact ⟨_, Or.inr rfl, hm2⟩
    have hJeq : familyJ 9 4 2 = ℱ'.map e.finsetCongr.toEmbedding := by
      rw [familyJ_def, ← hmap, maxIntersectingWithAvoid_map_equiv (by decide) e he0 ℳ]
    calc #ℱ = #(familyH 9 4 3) := (card_familyH_three_eq_two (by decide) (by decide)).symm
      _ = #(familyJ 9 4 2) := (card_familyJ_four_two_eq_familyH_three (by decide)).symm
      _ = #ℱ' := by rw [hJeq, card_map]
  refine ⟨sized_familyH 9 4 2, intersecting_familyH (by decide) (by decide),
    diversity_familyH_eq_avoid_zero (by decide) (by decide) (by decide),
    hℳsub, hmin, by rw [hci]; decide, hcard_eq, hnot_iso.1, hnot_iso.2⟩

/-! ### Exact high-diversity classification for `k = 4, n ≥ 9` -/

/-- For `n ≥ 9`, every `4`-uniform intersecting family `ℱ` on `Fin n` with `n - 4 < ℱ.diversity`
satisfies `#ℱ ≤ #(familyH n 4 2)`, with equality if and only if `ℱ` is isomorphic to
`familyH n 4 2`. -/
theorem card_le_familyH_two_and_eq_iff_iso_of_diversity_gt {n : ℕ} (hn : 8 < n)
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : n - 4 < ℱ.diversity) :
    #ℱ ≤ #(familyH n 4 2) ∧
      (#ℱ = #(familyH n 4 2) ↔ Finset.FamilyIsomorphic ℱ (familyH n 4 2)) := by
  by_cases hhi : ℱ.diversity ≤ (n - 3).choose 2
  · have h := case4_mid_diversity hn hsz hint hdiv hhi
    exact ⟨h.1, ⟨h.2, fun hIso ↦ hIso.card_eq⟩⟩
  · have hlt := case4_high_diversity_strict hn hsz hint (Nat.lt_of_not_ge hhi)
    exact ⟨hlt.le, ⟨fun hEq ↦ by omega, fun hIso ↦ absurd hIso.card_eq hlt.ne⟩⟩

end

end Papers.arxiv_2412_07974
