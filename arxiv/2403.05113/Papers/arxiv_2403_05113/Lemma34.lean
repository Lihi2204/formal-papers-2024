module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, Andrew Li,
   Tiffany Zhu, "On the set partitions that require maximum sorts through the $aba-$avoiding
   stack", arXiv:2403.05113, https://arxiv.org/abs/2403.05113. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05113.LengthPlusOneStructure

/-!
# Enumeration of Right-Heavy $|\mathrm{ind}_p(p_1)| = 2$ Partitions (Lemma 3.4)

This module proves **Lemma 3.4** (`lemma_3_4`) from `proofs.tex`
(lines 34–46):

* **Lemma 3.4** (`lemma_3_4`): for fixed $N \ge 3$, the number of inequivalent set partitions `p`
  satisfying $N(p) = N$, $|p| = 2N(p) + 1$, $\phi_{aba}^{N(p)-1}(p)$ unsorted, and
  $|\mathrm{ind}_p(p_1)| = \mathrm{mcount}(p_{[\mathrm{ind}_p^2(p_1)+1:|p|]}) = 2$ is
  $\binom{N}{2}$.
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section SplitUniqueHelper

/-- Splitting at the leftmost occurrence of `a` is unique. -/
theorem eq_of_append_cons_not_mem {A : Type*} {u₁ v₁ u₂ v₂ : List A} {a : A}
    (hu₁ : a ∉ u₁) (hu₂ : a ∉ u₂) (h : u₁ ++ a :: v₁ = u₂ ++ a :: v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons y ys =>
      have hay : a = y := (List.cons.inj h).1
      exact False.elim (hu₂ (hay ▸ List.mem_cons_self))
  | cons x xs ih =>
    cases u₂ with
    | nil =>
      have hxa : x = a := (List.cons.inj h).1
      exact False.elim (hu₁ (hxa ▸ List.mem_cons_self))
    | cons y ys =>
      obtain ⟨rfl, hrest⟩ := List.cons.inj h
      obtain ⟨hxs, hv⟩ := ih (fun hm ↦ hu₁ (List.mem_cons_of_mem x hm))
        (fun hm ↦ hu₂ (List.mem_cons_of_mem x hm)) hrest
      exact ⟨congrArg (x :: ·) hxs, hv⟩

end SplitUniqueHelper

section Lemma34Proof

variable {A : Type*} [DecidableEq A]

/-- Predicate on `List A` specifying the words counted in **Lemma 3.4** at alphabet count `N`. -/
def IsLemma34Word (N : ℕ) (p : List A) : Prop :=
  numAlphabets p = N ∧
    p.length = 2 * numAlphabets p + 1 ∧
    ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p) ∧
    ∃ hp : 0 < p.length,
      (indSingleton p (p[0]'hp)).card = 2 ∧
        mcount (subword p (indNth p ({p[0]'hp} : Set A) 2 + 1) p.length) = 2

theorem isLemma34Word_map_injective {B : Type*} [DecidableEq B] {f : A → B}
    (hf : Function.Injective f) (N : ℕ) (p : List A) :
    IsLemma34Word N (p.map f) ↔ IsLemma34Word N p := by
  unfold IsLemma34Word
  rw [numAlphabets_map_injective hf, phiAbaIter_map_injective hf, isSorted_map_injective hf]
  refine and_congr_right fun _ ↦ ?_
  refine and_congr (by simp) (and_congr_right fun _ ↦ ?_)
  refine ⟨?_, ?_⟩
  · rintro ⟨hmap_pos, hcard, hm⟩
    have hp : 0 < p.length := by simpa using hmap_pos
    have h0 : (p.map f)[0]'hmap_pos = f (p[0]'hp) := List.getElem_map _
    refine ⟨hp, ?_, ?_⟩
    · rw [h0, indSingleton_map_injective hf] at hcard
      exact hcard
    · rw [h0, indNth_singleton, indSingletonNth_map_injective hf, ← indNth_singleton,
        List.length_map, ← map_subword, mcount_map_injective hf] at hm
      exact hm
  · rintro ⟨hp, hcard, hm⟩
    have hmap_pos : 0 < (p.map f).length := by simp [hp]
    have h0 : (p.map f)[0]'hmap_pos = f (p[0]'hp) := List.getElem_map _
    refine ⟨hmap_pos, ?_, ?_⟩
    · rw [h0, indSingleton_map_injective hf]
      exact hcard
    · rw [h0, indNth_singleton, indSingletonNth_map_injective hf, ← indNth_singleton,
        List.length_map, ← map_subword, mcount_map_injective hf]
      exact hm

theorem isLemma34Word_of_wordEquiv {N : ℕ} {p q : List A} (h : WordEquiv p q) :
    IsLemma34Word N p ↔ IsLemma34Word N q := by
  rcases h with ⟨f, rfl⟩
  exact (isLemma34Word_map_injective f.injective N p).symm

/-- Canonical RGW representative for **Lemma 3.4** associated to `0 ≤ i < j < N`. -/
def word34 (N i j : ℕ) : List ℕ :=
  let b := List.range' 1 (N - 1)
  let s₂ := b.take i
  let aStar := i + 1
  let s₄ := (b.drop (i + 1)).take (j - i - 1)
  let s₃ := (b.drop (i + 1)).drop (j - i - 1)
  [0] ++ b ++ [0] ++ s₂ ++ [aStar] ++ s₃ ++ [aStar] ++ s₄

/-- Finite set of canonical RGWs counted in **Lemma 3.4**. -/
def lemma34RGWFinset (N : ℕ) : Finset (List ℕ) :=
  (orderedPairs N).image fun p ↦ word34 N p.1 p.2

theorem lemma34RGWFinset_def (N : ℕ) :
    lemma34RGWFinset N = (orderedPairs N).image (fun p ↦ word34 N p.1 p.2) := rfl

theorem word34_properties {N i j : ℕ} (hN : 3 ≤ N) (hij : i < j) (hj : j < N) :
    IsRGW (word34 N i j) ∧ IsLemma34Word N (word34 N i j) ∧
      (word34 N i j).count (i + 1) = 3 ∧
      ∀ x ∈ word34 N i j, x ≠ i + 1 → (word34 N i j).count x = 2 := by
  let b := List.range' 1 (N - 1)
  let s₂ := b.take i
  let aStar := i + 1
  let s₄ := (b.drop (i + 1)).take (j - i - 1)
  let s₃ := (b.drop (i + 1)).drop (j - i - 1)
  let u := s₂ ++ [aStar] ++ s₃ ++ [aStar] ++ s₄
  have hb_split : s₂ ++ [aStar] ++ (s₄ ++ s₃) = b := split_range'_at_pair hij hj
  have hb_nd : b.Nodup := List.nodup_range'
  have h0_not_b : 0 ∉ b := by simp [b]
  have hsplit_nd : (s₂ ++ [aStar] ++ (s₄ ++ s₃)).Nodup := by
    rw [hb_split]
    exact hb_nd
  have hs₂_nd : s₂.Nodup := List.Nodup.sublist (List.sublist_append_left _ _)
    (List.Nodup.sublist (List.sublist_append_left _ _) hsplit_nd)
  have hnd_tail : ([aStar] ++ (s₄ ++ s₃)).Nodup :=
    (List.nodup_append.mp (by simpa [List.append_assoc] using hsplit_nd)).2.1
  have hs₄₃_nd : (s₄ ++ s₃).Nodup := (List.nodup_cons.mp hnd_tail).2
  have hs₄_nd : s₄.Nodup := List.Nodup.sublist (List.sublist_append_left _ _) hs₄₃_nd
  have hs₃_nd : s₃.Nodup := List.Nodup.sublist (List.sublist_append_right _ _) hs₄₃_nd
  have ha_not_s₂ : aStar ∉ s₂ := fun h ↦
    (List.nodup_append.mp (List.Nodup.sublist (List.sublist_append_left _ _) hsplit_nd)).2.2
      aStar h aStar List.mem_cons_self rfl
  have ha_not_s₄₃ : aStar ∉ s₄ ++ s₃ := (List.nodup_cons.mp hnd_tail).1
  have ha_not_s₄ : aStar ∉ s₄ := fun h ↦ ha_not_s₄₃ (List.mem_append_left _ h)
  have ha_not_s₃ : aStar ∉ s₃ := fun h ↦ ha_not_s₄₃ (List.mem_append_right _ h)
  have hs₂_disj_u : ∀ x ∈ s₂, x ∉ [aStar] ++ s₃ ++ [aStar] ++ s₄ := by
    intro x hx
    have hxa : x ≠ aStar := fun h ↦ ha_not_s₂ (h ▸ hx)
    have hx_not_s₄₃ : x ∉ s₄ ++ s₃ := fun h ↦
      (List.nodup_append.mp (by simpa [List.append_assoc] using hsplit_nd)).2.2 x hx x
        (List.mem_cons_of_mem aStar h) rfl
    rw [List.mem_append, not_or] at hx_not_s₄₃
    simp [hxa, hx_not_s₄₃.2, hx_not_s₄₃.1]
  have h0_not_s₂ : 0 ∉ s₂ := fun h ↦ h0_not_b (hb_split ▸ by simp [h])
  have h0_not_s₃ : 0 ∉ s₃ := fun h ↦ h0_not_b (hb_split ▸ by simp [h])
  have h0_not_s₄ : 0 ∉ s₄ := fun h ↦ h0_not_b (hb_split ▸ by simp [h])
  have h0_ne_a : (0 : ℕ) ≠ aStar := by omega
  have h0_not_u : 0 ∉ u := by
    simp [u, h0_not_s₂, h0_not_s₃, h0_not_s₄, h0_ne_a]
  have hr_eq : word34 N i j = [0] ++ b ++ [0] ++ u := by
    dsimp only [word34, b, s₂, aStar, s₄, s₃, u]
    simp only [List.append_assoc]
  have hfa : firstAppearances (word34 N i j) = List.range N := by
    have hr_pfx : word34 N i j = (0 :: b) ++ ([0] ++ u) := by
      simp [hr_eq, List.append_assoc]
    rw [hr_pfx, firstAppearances_append_of_subset, cons_zero_range' (by omega),
      firstAppearances_of_nodup List.nodup_range]
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hxu
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem 0
      rw [← hb_split]
      simp only [u, List.mem_append, List.mem_singleton] at hxu ⊢
      rcases hxu with (((h1 | h2) | h3) | h4) | h5
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inr h3)
      · exact Or.inl (Or.inr h4)
      · exact Or.inr (Or.inl h5)
  obtain ⟨hrgw, hnum⟩ := isRGW_of_firstAppearances_eq_range hfa
  have hb_len : b.length = N - 1 := List.length_range'
  have hu_len : u.length = N := by
    have hbl := congrArg List.length hb_split
    simp only [List.length_append, List.length_singleton, hb_len] at hbl
    simp only [u, List.length_append, List.length_singleton]
    omega
  have hr_len : (word34 N i j).length = 2 * N + 1 := by
    rw [hr_eq]
    simp only [List.length_append, List.length_singleton, hb_len, hu_len]
    omega
  have hcnt_aStar : (word34 N i j).count aStar = 3 := by
    have hb_a : b.count aStar = 1 := List.count_eq_one_of_mem hb_nd (by
      rw [← hb_split]
      simp)
    have hu_a : u.count aStar = 2 := by
      simp [u, List.count_append, List.count_eq_zero_of_not_mem ha_not_s₂,
        List.count_eq_zero_of_not_mem ha_not_s₃, List.count_eq_zero_of_not_mem ha_not_s₄]
    rw [hr_eq, count_two_occ_split rfl h0_ne_a.symm, hb_a, hu_a]
  have hcnt_other : ∀ x ∈ word34 N i j, x ≠ aStar → (word34 N i j).count x = 2 := by
    intro x hx hxa
    by_cases hx0 : x = 0
    · subst hx0
      rw [hr_eq]
      simp [List.count_append, List.count_eq_zero_of_not_mem h0_not_b,
        List.count_eq_zero_of_not_mem h0_not_u]
    · have hxb : x ∈ b := by
        have hx_r : x ∈ List.range N := hfa ▸ mem_firstAppearances.mpr hx
        rw [← cons_zero_range' (by omega)] at hx_r
        rcases List.mem_cons.mp hx_r with rfl | hmem
        · exact absurd rfl hx0
        · exact hmem
      have hb_x : b.count x = 1 := List.count_eq_one_of_mem hb_nd hxb
      have hu_x : u.count x = b.count x := by
        have hac : ([aStar] : List ℕ).count x = 0 :=
          List.count_eq_zero_of_not_mem (by simp [hxa])
        rw [← hb_split]
        simp only [u, List.count_append, hac]
        omega
      rw [hr_eq, count_two_occ_split rfl hx0, hb_x, hu_x, hb_x]
  have hunsort : ¬ IsSorted (phiAbaIter (N - 1) (word34 N i j)) := by
    have hphi_u : phiAba u = rev s₃ ++ rev s₄ ++ [aStar, aStar] ++ rev s₂ := by
      have hu_pfx : u = s₂ ++ ([aStar] ++ s₃ ++ [aStar] ++ s₄) := by
        simp [u, List.append_assoc]
      rw [hu_pfx, phiAba_nodup_append_disjoint hs₂_nd hs₂_disj_u,
        phiAba_two_occ ha_not_s₃ ha_not_s₄, phiAba_nodup hs₃_nd, phiAba_nodup hs₄_nd]
    have hrev_eq : rev s₃ ++ rev s₄ ++ [aStar] ++ rev s₂ = rev b := by
      rw [← hb_split]
      simp [rev_append, List.append_assoc]
    have hphi_r : phiAba (word34 N i j) =
        (rev b ++ rev s₃ ++ rev s₄) ++ [aStar, aStar] ++ rev s₂ ++ [0, 0] := by
      rw [hr_eq, phiAba_two_occ h0_not_b h0_not_u, phiAba_nodup hb_nd, hphi_u]
      simp [List.append_assoc]
    have hrb_len2 : 2 ≤ (rev b).length := by
      simp only [length_rev, hb_len]
      omega
    have htrunc_phi : trunc (phiAba (word34 N i j)) =
        (rev b ++ rev b) ++ List.replicate 1 0 := by
      rw [hphi_r, trunc_mid_two_end_two _ _
        (by simp [rev_def, h0_not_b, h0_not_s₃, h0_not_s₄])
        (by simp [rev_def, h0_not_s₂]) h0_ne_a]
      have hassoc : rev b ++ rev s₃ ++ rev s₄ ++ [aStar] ++ rev s₂ =
          rev b ++ (rev s₃ ++ rev s₄ ++ [aStar] ++ rev s₂) := by
        simp [List.append_assoc]
      rw [hassoc, hrev_eq, trunc_double_of_nodup
        (by simpa [rev_def] using List.nodup_reverse.mpr hb_nd) hrb_len2]
      rfl
    have hstep : IsSorted (phiAbaIter (N - 1) (word34 N i j)) ↔
        IsSorted (phiAbaIter ((N - 1) - 1) ((rev b ++ rev b) ++ List.replicate 1 0)) := by
      conv_lhs => rw [show N - 1 = ((N - 1) - 1) + 1 by omega, phiAbaIter_succ]
      rw [isSorted_phiAbaIter_trunc_iff, htrunc_phi]
    rw [hstep]
    have hnum_rb : numAlphabets (rev b ++ rev b) = N - 1 := by
      rw [numAlphabets_def]
      rw [List.toFinset_append, Finset.union_idempotent, toFinset_rev,
        List.toFinset_card_of_nodup hb_nd, hb_len]
    have hlen_rb2 : (rev b ++ rev b).length ≤ 2 * (N - 1) := by
      simp only [List.length_append, length_rev, hb_len]
      omega
    apply (tail_unsorted_iff_double (by omega) (by omega) hnum_rb
      hlen_rb2 (by simp [rev_def, h0_not_b])).mpr
    have htake : (rev b ++ rev b).take (N - 1) = rev b := by
      have hrl : (rev b).length = N - 1 := by simp [hb_len]
      simp [hrl]
    rw [htake]
    exact ⟨rfl, by simpa [rev_def] using List.nodup_reverse.mpr hb_nd⟩
  refine ⟨hrgw, ?_, hcnt_aStar, hcnt_other⟩
  refine ⟨hnum, by omega, by rwa [hnum], ?_⟩
  have hpos : 0 < (word34 N i j).length := by omega
  refine ⟨hpos, ?_, ?_⟩
  · have h0 : (word34 N i j)[0]'hpos = 0 := by simp [hr_eq]
    rw [h0, card_indSingleton]
    exact hcnt_other 0 (by simp [hr_eq]) h0_ne_a
  · have h0 : (word34 N i j)[0]'hpos = 0 := by simp [hr_eq]
    rw [h0, indNth_singleton, hr_eq, indSingletonNth_two_occ_second h0_not_b h0_not_u,
      subword_two_occ_right_open]
    apply le_antisymm
    · rw [mcount_le_iff]
      intro c
      rw [card_indSingleton]
      by_cases hca : c = aStar
      · subst hca
        simp [u, List.count_append, List.count_eq_zero_of_not_mem ha_not_s₂,
          List.count_eq_zero_of_not_mem ha_not_s₃, List.count_eq_zero_of_not_mem ha_not_s₄]
      · have hac : ([aStar] : List ℕ).count c = 0 :=
          List.count_eq_zero_of_not_mem (by simp [hca])
        have hu_c : u.count c = b.count c := by
          rw [← hb_split]
          simp only [u, List.count_append, hac]
          omega
        rw [hu_c]
        exact Nat.le_trans (List.nodup_iff_count_le_one.mp hb_nd c) (by omega)
    · have hle := count_le_mcount u aStar
      have hu_a : u.count aStar = 2 := by
        simp [u, List.count_append, List.count_eq_zero_of_not_mem ha_not_s₂,
          List.count_eq_zero_of_not_mem ha_not_s₃, List.count_eq_zero_of_not_mem ha_not_s₄]
      omega

private theorem word34_injOn {N : ℕ} (hN : 3 ≤ N) :
    Set.InjOn (fun p : ℕ × ℕ ↦ word34 N p.1 p.2) (orderedPairs N) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, mem_orderedPairs] at h₁ h₂
  obtain ⟨_, _, hc₁, _⟩ := word34_properties hN h₁.1 h₁.2
  obtain ⟨_, _, _, hother₂⟩ := word34_properties hN h₂.1 h₂.2
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have hmem : i₁ + 1 ∈ word34 N i₂ j₂ := by
      rw [← heq]
      exact List.count_pos_iff.mp (by omega)
    have h2 := hother₂ (i₁ + 1) hmem (by omega)
    rw [← heq] at h2
    omega
  subst hi_eq
  let b := List.range' 1 (N - 1)
  let s₂ := b.take i₁
  let aStar := i₁ + 1
  let s₄₁ := (b.drop (i₁ + 1)).take (j₁ - i₁ - 1)
  let s₃₁ := (b.drop (i₁ + 1)).drop (j₁ - i₁ - 1)
  let s₄₂ := (b.drop (i₁ + 1)).take (j₂ - i₁ - 1)
  let s₃₂ := (b.drop (i₁ + 1)).drop (j₂ - i₁ - 1)
  have hw₁ : word34 N i₁ j₁ = ([0] ++ b ++ [0] ++ s₂ ++ [aStar]) ++ (s₃₁ ++ aStar :: s₄₁) := by
    change [0] ++ b ++ [0] ++ s₂ ++ [aStar] ++ s₃₁ ++ [aStar] ++ s₄₁ = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hw₂ : word34 N i₁ j₂ = ([0] ++ b ++ [0] ++ s₂ ++ [aStar]) ++ (s₃₂ ++ aStar :: s₄₂) := by
    change [0] ++ b ++ [0] ++ s₂ ++ [aStar] ++ s₃₂ ++ [aStar] ++ s₄₂ = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hw₁, hw₂] at heq
  have htail := List.append_cancel_left heq
  have ha₁ : aStar ∉ s₃₁ := by
    have hsp₁ : s₂ ++ [aStar] ++ (s₄₁ ++ s₃₁) = b := split_range'_at_pair h₁.1 h₁.2
    have hnd : (s₂ ++ [aStar] ++ (s₄₁ ++ s₃₁)).Nodup := by
      rw [hsp₁]
      exact List.nodup_range'
    have hnd' := (List.nodup_append.mp (by simpa [List.append_assoc] using hnd)).2.1
    exact fun h ↦ (List.nodup_cons.mp hnd').1 (List.mem_append_right _ h)
  have ha₂ : aStar ∉ s₃₂ := by
    have hsp₂ : s₂ ++ [aStar] ++ (s₄₂ ++ s₃₂) = b := split_range'_at_pair h₂.1 h₂.2
    have hnd : (s₂ ++ [aStar] ++ (s₄₂ ++ s₃₂)).Nodup := by
      rw [hsp₂]
      exact List.nodup_range'
    have hnd' := (List.nodup_append.mp (by simpa [List.append_assoc] using hnd)).2.1
    exact fun h ↦ (List.nodup_cons.mp hnd').1 (List.mem_append_right _ h)
  obtain ⟨_, hs₄_eq⟩ := eq_of_append_cons_not_mem ha₁ ha₂ htail
  have hlen_s₄ := congrArg List.length hs₄_eq
  have hl₁ : s₄₁.length = j₁ - i₁ - 1 := by
    simp only [s₄₁, b, List.length_take, List.length_drop, List.length_range']
    omega
  have hl₂ : s₄₂.length = j₂ - i₁ - 1 := by
    simp only [s₄₂, b, List.length_take, List.length_drop, List.length_range']
    omega
  exact Prod.ext rfl (by omega)

theorem card_lemma34RGWFinset {N : ℕ} (hN : 3 ≤ N) :
    (lemma34RGWFinset N).card = N.choose 2 := by
  unfold lemma34RGWFinset
  rw [Finset.card_image_of_injOn (word34_injOn hN), card_orderedPairs]

theorem mem_lemma34RGWFinset_iff {N : ℕ} (hN : 3 ≤ N) (r : List ℕ) :
    r ∈ lemma34RGWFinset N ↔ IsRGW r ∧ IsLemma34Word N r := by
  refine ⟨?_, ?_⟩
  · intro hr
    simp only [lemma34RGWFinset, Finset.mem_image, mem_orderedPairs] at hr
    rcases hr with ⟨⟨i, j⟩, ⟨hij, hj⟩, rfl⟩
    obtain ⟨hrgw, hw, _, _⟩ := word34_properties hN hij hj
    exact ⟨hrgw, hw⟩
  · rintro ⟨hrgw, hnum, hlen, hunsort, hr_pos, hp₁_card, hmcount⟩
    rw [hnum] at hlen hunsort
    have hC0 : clumpedCount r = 0 := by
      simpa [hnum] using corollary_2_3 (by rwa [hnum]) (Nat.zero_le _)
    have hC1 : clumpedCount (phiAba r) = 1 := by
      simpa [hnum] using corollary_2_3 (by rwa [hnum]) (by omega : 1 ≤ numAlphabets r)
    obtain ⟨aStar, ⟨haStar_mem, haStar_card, hother_card⟩, _⟩ :=
      lemma_3_2 (by rwa [hnum]) (by rwa [hnum])
    rw [card_indSingleton] at haStar_card hp₁_card
    have hother : ∀ a ∈ r, a ≠ aStar → r.count a = 2 := by
      intro a ha hne
      have h := hother_card a ha hne
      rwa [card_indSingleton] at h
    cases r with
    | nil => simp at hr_pos
    | cons p₁ rest =>
      simp only [List.getElem_cons_zero] at hp₁_card hmcount
      obtain ⟨s₁, u, hp₁s₁, hp₁u, hr_split⟩ := split_two_occ_cons hp₁_card
      have haStar_ne : aStar ≠ p₁ := fun h ↦ by
        rw [h] at haStar_card
        omega
      have hsum_a : s₁.count aStar + u.count aStar = 3 :=
        (count_two_occ_split hr_split haStar_ne).symm.trans haStar_card
      obtain ⟨hnd_u_if, hnd_s₁_if⟩ :=
        nodup_side_of_aStar_count_one hr_split hp₁s₁ hp₁u hC0 hC1 hother
      rw [indNth_singleton, hr_split, indSingletonNth_two_occ_second hp₁s₁ hp₁u,
        subword_two_occ_right_open] at hmcount
      obtain ⟨hl_m1, hr_m2⟩ :=
        lemma_3_3 (p := p₁ :: rest) (by rwa [hnum]) (by rwa [hnum])
          (by simpa [card_indSingleton] using hp₁_card)
      have hl_sub : subword (p₁ :: rest) 1 (indNth (p₁ :: rest) ({(p₁ :: rest)[0]} : Set ℕ) 2) =
          [p₁] ++ s₁ ++ [p₁] := by
        rw [List.getElem_cons_zero, indNth_singleton, hr_split,
          indSingletonNth_two_occ_second hp₁s₁ hp₁u, subword_two_occ_left_closed]
      have hr_sub : subword (p₁ :: rest) (indNth (p₁ :: rest) ({(p₁ :: rest)[0]} : Set ℕ) 2)
          (p₁ :: rest).length = p₁ :: u := by
        rw [List.getElem_cons_zero, indNth_singleton, hr_split,
          indSingletonNth_two_occ_second hp₁s₁ hp₁u, subword_two_occ_right_closed]
      rw [hl_sub] at hl_m1
      rw [hr_sub] at hr_m2
      have hs₁_le2 : s₁.count aStar ≤ 2 := by
        have hle := (mcount_le_iff _ 2).mp hl_m1 aStar
        rw [card_indSingleton] at hle
        simpa [List.count_append, haStar_ne.symm] using hle
      have hu_le2 : u.count aStar ≤ 2 := by
        have hle := (mcount_le_iff _ 2).mp hr_m2 aStar
        rw [card_indSingleton] at hle
        simpa [haStar_ne.symm] using hle
      have hu_a2 : u.count aStar = 2 := by
        by_contra hne2
        have hu_a1 : u.count aStar = 1 := by omega
        have hu_nd := hnd_u_if hu_a1
        have hm_le1 : mcount u ≤ 1 := by
          rw [mcount_le_iff]
          intro c
          rw [card_indSingleton]
          exact List.nodup_iff_count_le_one.mp hu_nd c
        omega
      have hs₁_a1 : s₁.count aStar = 1 := by omega
      have hs₁_nd : s₁.Nodup := hnd_s₁_if hs₁_a1
      obtain ⟨s₂, s₃, s₄, has₂, has₃, has₄, hu_eq⟩ := split_two_occ_general hu_a2
      have hp₁s₂ : p₁ ∉ s₂ := fun h ↦ hp₁u (hu_eq ▸ by simp [h])
      have hp₁s₃ : p₁ ∉ s₃ := fun h ↦ hp₁u (hu_eq ▸ by simp [h])
      have hp₁s₄ : p₁ ∉ s₄ := fun h ↦ hp₁u (hu_eq ▸ by simp [h])
      have hphi_r_base : phiAba (p₁ :: rest) = phiAba s₁ ++ phiAba u ++ [p₁, p₁] := by
        rw [hr_split]
        exact phiAba_two_occ hp₁s₁ hp₁u
      have hcl_p₁ : IsClumped (phiAba (p₁ :: rest)) p₁ := by
        rw [hphi_r_base, isClumped_iff_exists_replicate]
        refine ⟨phiAba s₁ ++ phiAba u, [], 2, ?_, by simp, by simp⟩
        rw [List.mem_append, mem_phiAba, mem_phiAba, not_or]
        exact ⟨hp₁s₁, hp₁u⟩
      have hu_cl_contra : ∀ z ∈ u, z ≠ aStar → 2 ≤ u.count z → ¬ IsClumped (phiAba u) z := by
        intro z hzu hza hge2 hcl_u
        have hzp₁ : z ≠ p₁ := fun h ↦ hp₁u (h ▸ hzu)
        have hsum_z := (count_two_occ_split hr_split hzp₁).symm.trans
          (hother z (hr_split ▸ by simp [hzu]) hza)
        have hzs₁_not : z ∉ s₁ := List.count_eq_zero.mp (by omega)
        have hcl_tot : IsClumped (phiAba (p₁ :: rest)) z := by
          rw [hphi_r_base]
          exact isClumped_append_around_of_not_mem
            (by rwa [mem_phiAba]) (by simp [hzp₁]) hcl_u
        let S2 : Finset ℕ := {z, p₁}
        have hsub : S2 ⊆ (phiAba (p₁ :: rest)).toFinset.filter
            (fun y ↦ IsClumped (phiAba (p₁ :: rest)) y) := by
          intro y hy
          simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hy
          simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba]
          rcases hy with rfl | rfl
          · exact ⟨hr_split ▸ by simp [hzu], hcl_tot⟩
          · exact ⟨List.mem_cons_self, hcl_p₁⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hzp₁] at hle
        change 2 ≤ clumpedCount (phiAba (p₁ :: rest)) at hle
        omega
      obtain ⟨hs₂_nd, hs₃_nd, hs₄_nd, hs₂_disj, hphi_u⟩ :=
        two_aStar_block_phiAba (pre := [p₁] ++ s₁ ++ [p₁]) (post := [])
          (by simp [hr_split]) hu_eq has₂ has₃ has₄ hC0
          (fun c hcu hca ↦ hother c (hr_split ▸ by simp [hcu]) hca) hu_cl_contra
      have hphi_r : phiAba (p₁ :: rest) =
          (rev s₁ ++ rev s₃ ++ rev s₄) ++ [aStar, aStar] ++ rev s₂ ++ [p₁, p₁] := by
        rw [hphi_r_base, phiAba_nodup hs₁_nd, hphi_u]
        simp [List.append_assoc]
      let q := rev s₁ ++ rev s₃ ++ rev s₄ ++ [aStar] ++ rev s₂
      have hp₁_not_q : p₁ ∉ q := by
        simp [q, rev_def, hp₁s₁, hp₁s₂, hp₁s₃, hp₁s₄, haStar_ne.symm]
      have htrunc_phi : trunc (phiAba (p₁ :: rest)) = trunc q ++ List.replicate 1 p₁ := by
        rw [hphi_r]
        have h := trunc_mid_two_end_two (rev s₁ ++ rev s₃ ++ rev s₄) (rev s₂)
          (by simp [rev_def, hp₁s₁, hp₁s₃, hp₁s₄])
          (by simp [rev_def, hp₁s₂]) haStar_ne.symm
        simpa [q, List.append_assoc] using h
      have hq_len : q.length = 2 * (N - 1) := by
        have hrl : (p₁ :: rest).length = s₁.length + s₂.length + s₃.length + s₄.length + 4 := by
          rw [hr_split, hu_eq]
          simp only [List.length_append, List.length_singleton]
          omega
        simp only [q, List.length_append, length_rev, List.length_singleton]
        omega
      have hq_fin : (trunc q).toFinset = (p₁ :: rest).toFinset.erase p₁ := by
        ext c
        simp only [List.mem_toFinset, mem_trunc, Finset.mem_erase]
        refine ⟨fun hc ↦ ⟨fun h ↦ hp₁_not_q (h ▸ hc), ?_⟩, fun ⟨hcp₁, hcr⟩ ↦ ?_⟩
        · rw [hr_split, hu_eq]
          simp only [q, List.mem_append, List.mem_singleton, rev_def, List.mem_reverse] at hc ⊢
          rcases hc with (((h1 | h2) | h3) | rfl) | h4
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
          · exact Or.inr (Or.inr h3)
          · exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl h4))))
        · rw [hr_split, hu_eq] at hcr
          simp only [q, List.mem_append, List.mem_singleton, rev_def, List.mem_reverse] at hcr ⊢
          rcases hcr with (((rfl | h1) | rfl) | ((((h2 | rfl) | h3) | rfl) | h4))
          · exact absurd rfl hcp₁
          · simp [h1]
          · exact absurd rfl hcp₁
          · simp [h2]
          · simp
          · simp [h3]
          · simp
          · simp [h4]
      have hnum_tq : numAlphabets (trunc q) = N - 1 := by
        rw [numAlphabets_def] at hnum ⊢
        rw [hq_fin, Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self), hnum]
      have hunsort_tq : ¬ IsSorted (phiAbaIter ((N - 1) - 1) (trunc q ++ List.replicate 1 p₁)) := by
        intro hsort
        apply hunsort
        rw [show N - 1 = ((N - 1) - 1) + 1 by omega, phiAbaIter_succ,
          isSorted_phiAbaIter_trunc_iff, htrunc_phi]
        exact hsort
      obtain ⟨htq_dbl, htq_nd⟩ :=
        (tail_unsorted_iff_double (by omega) (by omega) hnum_tq
          (le_trans (length_trunc_le q) (by omega))
          (by simpa using hp₁_not_q)).mp hunsort_tq
      let v := (trunc q).take (N - 1)
      have hv_len : v.length = N - 1 := by
        have hl1 := congrArg List.length htq_dbl
        have hnum_v : (trunc q).toFinset.card = v.length := by
          have hf : (v ++ v).toFinset = v.toFinset := by simp
          rw [htq_dbl, hf, List.toFinset_card_of_nodup htq_nd]
        change (trunc q).length = (v ++ v).length at hl1
        simp only [List.length_append] at hl1
        change (trunc q).toFinset.card = N - 1 at hnum_tq
        omega
      have htq_eq_q : trunc q = q := by
        apply trunc_eq_self_of_length_eq
        have hl1 := congrArg List.length htq_dbl
        change (trunc q).length = (v ++ v).length at hl1
        simp only [List.length_append, hv_len] at hl1
        omega
      have hq_vv : q = v ++ v := htq_eq_q ▸ htq_dbl
      have ha_in_s₁ : aStar ∈ rev s₁ := by
        rw [rev_def, List.mem_reverse]
        exact List.count_pos_iff.mp (by omega)
      obtain ⟨i₀, hi₀, hget_i₀⟩ := List.getElem_of_mem ha_in_s₁
      let j₀ := s₁.length + s₃.length + s₄.length
      have hj₀_lt : j₀ < q.length := by
        simp only [q, List.length_append, length_rev, List.length_singleton]
        omega
      have hi₀_lt_j₀ : i₀ < j₀ := by
        simp only [length_rev] at hi₀
        omega
      have hq_i₀ : q[i₀]'(lt_trans hi₀_lt_j₀ hj₀_lt) = aStar := by
        have hi₀_1 : i₀ < (rev s₁ ++ rev s₃ ++ rev s₄ ++ [aStar]).length := by
          simp only [List.length_append, length_rev, List.length_singleton] at hi₀ ⊢
          omega
        have hi₀_2 : i₀ < (rev s₁ ++ rev s₃ ++ rev s₄).length := by
          simp only [List.length_append, length_rev] at hi₀ ⊢
          omega
        have hi₀_3 : i₀ < (rev s₁ ++ rev s₃).length := by
          simp only [List.length_append, length_rev] at hi₀ ⊢
          omega
        dsimp [q]
        rw [List.getElem_append_left hi₀_1, List.getElem_append_left hi₀_2,
          List.getElem_append_left hi₀_3, List.getElem_append_left hi₀]
        exact hget_i₀
      have hq_j₀ : q[j₀]'hj₀_lt = aStar := by
        have hj₀_1 : j₀ < (rev s₁ ++ rev s₃ ++ rev s₄ ++ [aStar]).length := by
          simp only [List.length_append, length_rev, List.length_singleton, j₀]
          omega
        have hj₀_eq : (rev s₁ ++ rev s₃ ++ rev s₄).length = j₀ := by
          simp only [List.length_append, length_rev, j₀]
        dsimp [q]
        rw [List.getElem_append_left hj₀_1, List.getElem_append_right (le_of_eq hj₀_eq)]
        simp
      have hj₀_shift :=
        eq_shift_of_double_nodup hq_vv htq_nd hv_len hi₀_lt_j₀ hj₀_lt (hq_i₀.trans hq_j₀.symm)
      have hs₃₄_bound : s₃.length + s₄.length < N - 1 := by
        simp only [length_rev] at hi₀
        omega
      have hs₁_len : s₁.length = N - 1 := by
        have hs₁_sub : s₁.toFinset ⊆ (p₁ :: rest).toFinset.erase p₁ := by
          intro c hc
          have hcm := List.mem_toFinset.mp hc
          exact Finset.mem_erase.mpr ⟨fun h ↦ hp₁s₁ (h ▸ hcm), hr_split ▸ by simp [hcm]⟩
        have hs₁_le : s₁.length ≤ N - 1 := by
          rw [← List.toFinset_card_of_nodup hs₁_nd]
          have hle := Finset.card_le_card hs₁_sub
          rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)] at hle
          have hbd : numAlphabets (p₁ :: rest) - 1 ≤ N - 1 := by omega
          exact le_trans hle hbd
        by_contra hne_len
        have hlt_card : s₁.toFinset.card < ((p₁ :: rest).toFinset.erase p₁).card := by
          rw [List.toFinset_card_of_nodup hs₁_nd,
            Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)]
          change s₁.length < numAlphabets (p₁ :: rest) - 1
          omega
        obtain ⟨c, hc_er, hc_not_s₁_fin⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
        have hc_not_s₁ : c ∉ s₁ := fun h ↦ hc_not_s₁_fin (List.mem_toFinset.mpr h)
        have hcp₁ : c ≠ p₁ := (Finset.mem_erase.mp hc_er).1
        have hcr : c ∈ p₁ :: rest := List.mem_toFinset.mp (Finset.mem_erase.mp hc_er).2
        have hca : c ≠ aStar := fun h ↦ hc_not_s₁ (h ▸ List.count_pos_iff.mp (by omega))
        have hac : ([aStar] : List ℕ).count c = 0 :=
          List.count_eq_zero_of_not_mem (by simp [hca])
        have hu_c2 : u.count c = 2 := by
          have hsum_c := (count_two_occ_split hr_split hcp₁).symm.trans (hother c hcr hca)
          have hs₁_0 : s₁.count c = 0 := List.count_eq_zero_of_not_mem hc_not_s₁
          omega
        have hc_not_s₂ : c ∉ s₂ := by
          intro hcs₂
          have hdis := hs₂_disj c hcs₂
          rw [List.mem_append, not_or] at hdis
          have hs₂_1 : s₂.count c ≤ 1 := List.nodup_iff_count_le_one.mp hs₂_nd c
          simp only [hu_eq, List.count_append, hac,
            List.count_eq_zero_of_not_mem hdis.1, List.count_eq_zero_of_not_mem hdis.2] at hu_c2
          omega
        have hs₃_c1 : c ∈ rev s₃ := by
          rw [rev_def, List.mem_reverse]
          have hs₄_1 : s₄.count c ≤ 1 := List.nodup_iff_count_le_one.mp hs₄_nd c
          simp only [hu_eq, List.count_append, hac,
            List.count_eq_zero_of_not_mem hc_not_s₂] at hu_c2
          exact List.count_pos_iff.mp (by omega)
        have hs₄_c1 : c ∈ rev s₄ := by
          rw [rev_def, List.mem_reverse]
          have hs₃_1 : s₃.count c ≤ 1 := List.nodup_iff_count_le_one.mp hs₃_nd c
          simp only [hu_eq, List.count_append, hac,
            List.count_eq_zero_of_not_mem hc_not_s₂] at hu_c2
          exact List.count_pos_iff.mp (by omega)
        obtain ⟨k₁, hk₁, hgk₁⟩ := List.getElem_of_mem hs₃_c1
        obtain ⟨k₂, hk₂, hgk₂⟩ := List.getElem_of_mem hs₄_c1
        let idx₁ := s₁.length + k₁
        let idx₂ := s₁.length + s₃.length + k₂
        have hidx_lt : idx₁ < idx₂ := by
          simp only [length_rev] at hk₁
          omega
        have hidx₂_lt : idx₂ < q.length := by
          simp only [q, List.length_append, length_rev, List.length_singleton] at hk₂ ⊢
          omega
        have hq_idx₁ : q[idx₁]'(lt_trans hidx_lt hidx₂_lt) = c := by
          have hl1 : idx₁ < (rev s₁ ++ rev s₃ ++ rev s₄ ++ [aStar]).length := by
            simp only [List.length_append, length_rev, List.length_singleton, idx₁] at hk₁ ⊢
            omega
          have hl2 : idx₁ < (rev s₁ ++ rev s₃ ++ rev s₄).length := by
            simp only [List.length_append, length_rev, idx₁] at hk₁ ⊢
            omega
          have hl3 : idx₁ < (rev s₁ ++ rev s₃).length := by
            simp only [List.length_append, length_rev, idx₁] at hk₁ ⊢
            omega
          dsimp [q]
          rw [List.getElem_append_left hl1, List.getElem_append_left hl2,
            List.getElem_append_left hl3, List.getElem_append_right (by simp [idx₁])]
          simpa [idx₁] using hgk₁
        have hq_idx₂ : q[idx₂]'hidx₂_lt = c := by
          have hr1 : idx₂ < (rev s₁ ++ rev s₃ ++ rev s₄ ++ [aStar]).length := by
            simp only [List.length_append, length_rev, List.length_singleton, idx₂] at hk₂ ⊢
            omega
          have hr2 : idx₂ < (rev s₁ ++ rev s₃ ++ rev s₄).length := by
            simp only [List.length_append, length_rev, idx₂] at hk₂ ⊢
            omega
          dsimp [q]
          rw [List.getElem_append_left hr1, List.getElem_append_left hr2,
            List.getElem_append_right (by simp [idx₂])]
          have hsub : idx₂ - (s₁.length + s₃.length) = k₂ := by
            dsimp [idx₂]
            omega
          simpa [hsub] using hgk₂
        have hshift := eq_shift_of_double_nodup hq_vv htq_nd hv_len hidx_lt hidx₂_lt
          (hq_idx₁.trans hq_idx₂.symm)
        simp only [length_rev] at hk₁ hk₂
        omega
      have hv_eq_revs₁ : v = rev s₁ := by
        have htake : q.take (N - 1) = rev s₁ := by
          have hrl : (rev s₁).length = N - 1 := by simp [hs₁_len]
          simp [q, hrl]
        rw [← htake, ← htq_eq_q]
      have hrev_tail : rev s₃ ++ rev s₄ ++ [aStar] ++ rev s₂ = rev s₁ := by
        have heq_q : rev s₁ ++ (rev s₃ ++ rev s₄ ++ [aStar] ++ rev s₂) = rev s₁ ++ rev s₁ := by
          simpa [q, hv_eq_revs₁, List.append_assoc] using hq_vv
        exact List.append_cancel_left heq_q
      have hs₁_decomp : s₂ ++ [aStar] ++ s₄ ++ s₃ = s₁ := by
        simpa [rev_append, List.append_assoc] using congrArg rev hrev_tail
      have hfa_r : firstAppearances (p₁ :: rest) = p₁ :: s₁ := by
        have hr_pfx : p₁ :: rest = (p₁ :: s₁) ++ ([p₁] ++ u) := by
          simp [hr_split, List.append_assoc]
        rw [hr_pfx, firstAppearances_append_of_subset,
          firstAppearances_of_nodup (List.nodup_cons.mpr ⟨hp₁s₁, hs₁_nd⟩)]
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hxu
        · exact List.mem_cons_self
        · apply List.mem_cons_of_mem p₁
          rw [← hs₁_decomp]
          simp only [hu_eq, List.mem_append, List.mem_singleton] at hxu ⊢
          rcases hxu with (((h1 | h2) | h3) | h4) | h5
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inr h3
          · exact Or.inl (Or.inl (Or.inr h4))
          · exact Or.inl (Or.inr h5)
      have hps₁_range : p₁ :: s₁ = List.range N := by
        rw [← hfa_r, firstAppearances_of_isRGW hrgw, hnum]
      rw [← cons_zero_range' (by omega)] at hps₁_range
      rcases List.cons.inj hps₁_range with ⟨hp₁_zero, hs₁_range⟩
      subst hp₁_zero
      let i := s₂.length
      let j := s₂.length + 1 + s₄.length
      have hj_lt : j < N := by
        have hl := congrArg List.length hs₁_decomp
        simp only [List.length_append, List.length_singleton, hs₁_len] at hl
        omega
      have hij : i < j := by omega
      have ha_val : aStar = i + 1 := by
        have hcomb : s₂ ++ [aStar] ++ s₄ ++ s₃ = List.range' 1 (N - 1) :=
          hs₁_decomp.trans hs₁_range
        have hi_lt_comb : i < (s₂ ++ [aStar] ++ s₄ ++ s₃).length := by
          simp only [List.length_append, List.length_singleton, i]
          omega
        have hget : (s₂ ++ [aStar] ++ s₄ ++ s₃)[i]'hi_lt_comb = i + 1 := by
          simp only [hcomb, List.getElem_range']
          omega
        have hlt1 : i < (s₂ ++ [aStar] ++ s₄).length := by
          simp only [List.length_append, List.length_singleton, i]
          omega
        have hlt2 : i < (s₂ ++ [aStar]).length := by simp [i]
        rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2,
          List.getElem_append_right (le_refl _)] at hget
        simpa [i] using hget
      have hs₂_take : s₂ = (List.range' 1 (N - 1)).take i := by
        rw [← hs₁_range, ← hs₁_decomp]
        have hassoc : s₂ ++ [aStar] ++ s₄ ++ s₃ = s₂ ++ ([aStar] ++ s₄ ++ s₃) := by
          simp [List.append_assoc]
        rw [hassoc, List.take_left' rfl]
      have hdrop_s₁ : (List.range' 1 (N - 1)).drop (i + 1) = s₄ ++ s₃ := by
        rw [← hs₁_range, ← hs₁_decomp]
        have hassoc : s₂ ++ [aStar] ++ s₄ ++ s₃ = (s₂ ++ [aStar]) ++ (s₄ ++ s₃) := by
          simp [List.append_assoc]
        have hlen_sa : (s₂ ++ [aStar]).length = i + 1 := by simp [i]
        rw [hassoc, ← hlen_sa, List.drop_left]
      have hs₄_take : s₄ = ((List.range' 1 (N - 1)).drop (i + 1)).take (j - i - 1) := by
        rw [hdrop_s₁, show j - i - 1 = s₄.length by omega, List.take_left]
      have hs₃_drop : s₃ = ((List.range' 1 (N - 1)).drop (i + 1)).drop (j - i - 1) := by
        rw [hdrop_s₁, show j - i - 1 = s₄.length by omega, List.drop_left]
      simp only [lemma34RGWFinset, Finset.mem_image, mem_orderedPairs]
      refine ⟨(i, j), ⟨hij, hj_lt⟩, ?_⟩
      change word34 N i j = 0 :: rest
      unfold word34
      dsimp only
      rw [← hs₂_take, ← hs₄_take, ← hs₃_drop, ← ha_val, ← hs₁_range, hr_split, hu_eq]
      simp only [List.append_assoc]

/-- **Lemma 3.4** (`proofs.tex`, lines 36–38):
For fixed $N \ge 3$ over an infinite alphabet `A`, the number of inequivalent set partitions `p`
with $N(p) = N$, $|p| = 2N(p) + 1$, $\phi_{aba}^{N(p)-1}(p)$ unsorted, and
$|\mathrm{ind}_p(p_1)| = \mathrm{mcount}(p_{[\mathrm{ind}_p^2(p_1)+1:|p|]}) = 2$ is
$\binom{N}{2}$. -/
theorem lemma_3_4 [Infinite A] {N : ℕ} (hN : 3 ≤ N) :
    Nat.card { q : Quotient (wordEquivSetoid A) //
      OnWordClass (IsLemma34Word (A := A) N) isLemma34Word_of_wordEquiv q } = N.choose 2 := by
  rw [natCard_quotient_eq_finset_rgw (IsLemma34Word (A := A) N) isLemma34Word_of_wordEquiv
    (IsLemma34Word (A := ℕ) N)
    (fun r ↦ isLemma34Word_map_injective (Infinite.natEmbedding A).injective N r)
    (lemma34RGWFinset N) (mem_lemma34RGWFinset_iff hN)]
  exact card_lemma34RGWFinset hN

end Lemma34Proof

end Papers.arxiv_2403_05113
