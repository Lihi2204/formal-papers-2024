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

public import Papers.arxiv_2403_05113.Lemma34

/-!
# Enumeration of Left-Heavy $|\mathrm{ind}_p(p_1)| = 2$ Partitions (Lemma 3.5)

This module proves **Lemma 3.5** (`lemma_3_5`) from `proofs.tex`
(lines 48–60), together with the disjointness and exhaustion of the $|\mathrm{ind}_p(p_1)| = 2$
cases combining **Lemmas 3.3, 3.4, and 3.5**:

* **Lemma 3.5** (`lemma_3_5`): for fixed $N \ge 3$, the number of inequivalent set partitions `p`
  satisfying $N(p) = N$, $|p| = 2N(p) + 1$, $\phi_{aba}^{N(p)-1}(p)$ unsorted, and
  $|\mathrm{ind}_p(p_1)| = \mathrm{mcount}(p_{[1:\mathrm{ind}_p^2(p_1)-1]}) = 2$ is
  $\binom{N}{2}$.
* `disjoint_lemma34_lemma35` and `mem_lemma34_or_lemma35_of_count_first_two`: the canonical RGW
  families of **Lemmas 3.4** and **3.5** are disjoint and together exhaust all canonical RGWs with
  $|\mathrm{ind}_p(p_1)| = 2$, $|p| = 2N(p) + 1$, and $\phi_{aba}^{N(p)-1}(p)$ unsorted.
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section Lemma35Proof

variable {A : Type*} [DecidableEq A]

private theorem firstAppearances_two_aStar_left
    {p₁ aStar : A} {s₁ s₂ s₃ s₄ : List A}
    (hnd : (p₁ :: (s₁ ++ [aStar] ++ s₂ ++ s₃)).Nodup)
    (hs₄_eq : s₁ ++ [aStar] ++ s₃ ++ s₂ = s₄) :
    firstAppearances ([p₁] ++ (s₁ ++ [aStar] ++ s₂ ++ [aStar] ++ s₃) ++ [p₁] ++ s₄) =
      p₁ :: (s₁ ++ [aStar] ++ s₂ ++ s₃) := by
  let pfx := p₁ :: (s₁ ++ [aStar] ++ s₂)
  have hpfx_s₃ : pfx ++ s₃ = p₁ :: (s₁ ++ [aStar] ++ s₂ ++ s₃) := by
    simp [pfx, List.append_assoc]
  have hpfx_s₃_nd : (pfx ++ s₃).Nodup := hpfx_s₃.symm ▸ hnd
  have hpfx_nd : pfx.Nodup := List.Nodup.sublist (List.sublist_append_left _ _) hpfx_s₃_nd
  have hs₃_nd : s₃.Nodup := List.Nodup.sublist (List.sublist_append_right _ _) hpfx_s₃_nd
  have ha_pfx : aStar ∈ pfx := by simp [pfx]
  have hdisj_s₃ : ∀ x ∈ pfx ++ [aStar], x ∉ s₃ := by
    intro x hx hxs₃
    have hx_pfx : x ∈ pfx := by
      rcases List.mem_append.mp hx with hxp | hxa
      · exact hxp
      · exact (List.mem_singleton.mp hxa) ▸ ha_pfx
    exact (List.nodup_append.mp hpfx_s₃_nd).2.2 x hx_pfx x hxs₃ rfl
  have hgroup : [p₁] ++ (s₁ ++ [aStar] ++ s₂ ++ [aStar] ++ s₃) ++ [p₁] ++ s₄ =
      ((pfx ++ [aStar]) ++ s₃) ++ ([p₁] ++ s₄) := by
    simp [pfx, List.append_assoc]
  rw [hgroup, firstAppearances_append_of_subset, firstAppearances_append_disjoint hdisj_s₃,
    firstAppearances_append_of_subset, firstAppearances_of_nodup hpfx_nd,
    firstAppearances_of_nodup hs₃_nd, hpfx_s₃]
  · intro x hx
    exact (List.mem_singleton.mp hx) ▸ ha_pfx
  · intro x hx
    rw [← hs₄_eq] at hx
    simp only [pfx, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
    rcases hx with rfl | (((h1 | rfl) | h3) | h2)
    · simp
    · simp [h1]
    · simp
    · simp [h3]
    · simp [h2]

/-- Predicate on `List A` specifying the words counted in **Lemma 3.5** at alphabet count `N`. -/
def IsLemma35Word (N : ℕ) (p : List A) : Prop :=
  numAlphabets p = N ∧
    p.length = 2 * numAlphabets p + 1 ∧
    ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p) ∧
    ∃ hp : 0 < p.length,
      (indSingleton p (p[0]'hp)).card = 2 ∧
        mcount (subword p 1 (indNth p ({p[0]'hp} : Set A) 2 - 1)) = 2

theorem isLemma35Word_map_injective {B : Type*} [DecidableEq B] {f : A → B}
    (hf : Function.Injective f) (N : ℕ) (p : List A) :
    IsLemma35Word N (p.map f) ↔ IsLemma35Word N p := by
  unfold IsLemma35Word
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
        ← map_subword, mcount_map_injective hf] at hm
      exact hm
  · rintro ⟨hp, hcard, hm⟩
    have hmap_pos : 0 < (p.map f).length := by simp [hp]
    have h0 : (p.map f)[0]'hmap_pos = f (p[0]'hp) := List.getElem_map _
    refine ⟨hmap_pos, ?_, ?_⟩
    · rw [h0, indSingleton_map_injective hf]
      exact hcard
    · rw [h0, indNth_singleton, indSingletonNth_map_injective hf, ← indNth_singleton,
        ← map_subword, mcount_map_injective hf]
      exact hm

theorem isLemma35Word_of_wordEquiv {N : ℕ} {p q : List A} (h : WordEquiv p q) :
    IsLemma35Word N p ↔ IsLemma35Word N q := by
  rcases h with ⟨f, rfl⟩
  exact (isLemma35Word_map_injective f.injective N p).symm

/-- Canonical RGW representative for **Lemma 3.5** associated to `0 ≤ i < j < N`. -/
def word35 (N i j : ℕ) : List ℕ :=
  let b := List.range' 1 (N - 1)
  let s₁ := b.take i
  let aStar := i + 1
  let s₂ := (b.drop (i + 1)).take (j - i - 1)
  let s₃ := (b.drop (i + 1)).drop (j - i - 1)
  let s₄ := s₁ ++ [aStar] ++ s₃ ++ s₂
  [0] ++ s₁ ++ [aStar] ++ s₂ ++ [aStar] ++ s₃ ++ [0] ++ s₄

/-- Finite set of canonical RGWs counted in **Lemma 3.5**. -/
def lemma35RGWFinset (N : ℕ) : Finset (List ℕ) :=
  (orderedPairs N).image fun p ↦ word35 N p.1 p.2

theorem word35_properties {N i j : ℕ} (hN : 3 ≤ N) (hij : i < j) (hj : j < N) :
    IsRGW (word35 N i j) ∧ IsLemma35Word N (word35 N i j) ∧
      (word35 N i j).count (i + 1) = 3 ∧
      ∀ x ∈ word35 N i j, x ≠ i + 1 → (word35 N i j).count x = 2 := by
  let b := List.range' 1 (N - 1)
  let s₁ := b.take i
  let aStar := i + 1
  let s₂ := (b.drop (i + 1)).take (j - i - 1)
  let s₃ := (b.drop (i + 1)).drop (j - i - 1)
  let u := s₁ ++ [aStar] ++ s₂ ++ [aStar] ++ s₃
  let s₄ := s₁ ++ [aStar] ++ s₃ ++ s₂
  have hb_split : s₁ ++ [aStar] ++ (s₂ ++ s₃) = b := split_range'_at_pair hij hj
  have hb_split_assoc : s₁ ++ [aStar] ++ s₂ ++ s₃ = b := by
    simpa [List.append_assoc] using hb_split
  have hb_nd : b.Nodup := List.nodup_range'
  have h0_not_b : 0 ∉ b := by simp [b]
  have hsplit_nd : (s₁ ++ [aStar] ++ (s₂ ++ s₃)).Nodup := by
    rw [hb_split]
    exact hb_nd
  have hs₁_nd : s₁.Nodup := List.Nodup.sublist (List.sublist_append_left _ _)
    (List.Nodup.sublist (List.sublist_append_left _ _) hsplit_nd)
  have hnd_tail : ([aStar] ++ (s₂ ++ s₃)).Nodup :=
    (List.nodup_append.mp (by simpa [List.append_assoc] using hsplit_nd)).2.1
  have hs₂₃_nd : (s₂ ++ s₃).Nodup := (List.nodup_cons.mp hnd_tail).2
  have hs₂_nd : s₂.Nodup := List.Nodup.sublist (List.sublist_append_left _ _) hs₂₃_nd
  have hs₃_nd : s₃.Nodup := List.Nodup.sublist (List.sublist_append_right _ _) hs₂₃_nd
  have hs₄_perm : s₄.Perm b := by
    have hp23 : (s₃ ++ s₂).Perm (s₂ ++ s₃) := List.perm_append_comm
    have hp1 : (s₁ ++ [aStar] ++ (s₃ ++ s₂)).Perm (s₁ ++ [aStar] ++ (s₂ ++ s₃)) :=
      List.Perm.append_left _ hp23
    have hs₄_assoc : s₄ = s₁ ++ [aStar] ++ (s₃ ++ s₂) := by simp [s₄, List.append_assoc]
    rw [hs₄_assoc, ← hb_split]
    exact hp1
  have hs₄_nd : s₄.Nodup := hs₄_perm.nodup_iff.mpr hb_nd
  have ha_not_s₁ : aStar ∉ s₁ := fun h ↦
    (List.nodup_append.mp (List.Nodup.sublist (List.sublist_append_left _ _) hsplit_nd)).2.2
      aStar h aStar List.mem_cons_self rfl
  have ha_not_s₂₃ : aStar ∉ s₂ ++ s₃ := (List.nodup_cons.mp hnd_tail).1
  have ha_not_s₂ : aStar ∉ s₂ := fun h ↦ ha_not_s₂₃ (List.mem_append_left _ h)
  have ha_not_s₃ : aStar ∉ s₃ := fun h ↦ ha_not_s₂₃ (List.mem_append_right _ h)
  have hs₁_disj_u : ∀ x ∈ s₁, x ∉ [aStar] ++ s₂ ++ [aStar] ++ s₃ := by
    intro x hx
    have hxa : x ≠ aStar := fun h ↦ ha_not_s₁ (h ▸ hx)
    have hx_not_s₂₃ : x ∉ s₂ ++ s₃ := fun h ↦
      (List.nodup_append.mp (by simpa [List.append_assoc] using hsplit_nd)).2.2 x hx x
        (List.mem_cons_of_mem aStar h) rfl
    rw [List.mem_append, not_or] at hx_not_s₂₃
    simp [hxa, hx_not_s₂₃.1, hx_not_s₂₃.2]
  have h0_not_s₁ : 0 ∉ s₁ := fun h ↦ h0_not_b (hb_split ▸ by simp [h])
  have h0_not_s₂ : 0 ∉ s₂ := fun h ↦ h0_not_b (hb_split ▸ by simp [h])
  have h0_not_s₃ : 0 ∉ s₃ := fun h ↦ h0_not_b (hb_split ▸ by simp [h])
  have h0_ne_a : (0 : ℕ) ≠ aStar := by omega
  have h0_not_u : 0 ∉ u := by
    simp [u, h0_not_s₁, h0_not_s₂, h0_not_s₃, h0_ne_a]
  have h0_not_s₄ : 0 ∉ s₄ := fun h ↦ h0_not_b (hs₄_perm.subset h)
  have hr_eq : word35 N i j = [0] ++ u ++ [0] ++ s₄ := by
    dsimp only [word35, b, s₁, aStar, s₂, s₃, u, s₄]
    simp only [List.append_assoc]
  have hfa : firstAppearances (word35 N i j) = List.range N := by
    have h0b_nd : (0 :: (s₁ ++ [aStar] ++ s₂ ++ s₃)).Nodup := by
      rw [hb_split_assoc]
      exact List.nodup_cons.mpr ⟨h0_not_b, hb_nd⟩
    rw [hr_eq, firstAppearances_two_aStar_left h0b_nd rfl, hb_split_assoc,
      cons_zero_range' (by omega)]
  obtain ⟨hrgw, hnum⟩ := isRGW_of_firstAppearances_eq_range hfa
  have hb_len : b.length = N - 1 := List.length_range'
  have hs₄_len : s₄.length = N - 1 := hs₄_perm.length_eq.trans hb_len
  have hu_len : u.length = N := by
    have hbl := congrArg List.length hb_split
    simp only [List.length_append, List.length_singleton, hb_len] at hbl
    simp only [u, List.length_append, List.length_singleton]
    omega
  have hr_len : (word35 N i j).length = 2 * N + 1 := by
    rw [hr_eq]
    simp only [List.length_append, List.length_singleton, hu_len, hs₄_len]
    omega
  have hcnt_aStar : (word35 N i j).count aStar = 3 := by
    have hs₄_a : s₄.count aStar = 1 := List.count_eq_one_of_mem hs₄_nd (by simp [s₄])
    have hu_a : u.count aStar = 2 := by
      simp [u, List.count_append, List.count_eq_zero_of_not_mem ha_not_s₁,
        List.count_eq_zero_of_not_mem ha_not_s₂, List.count_eq_zero_of_not_mem ha_not_s₃]
    rw [hr_eq, count_two_occ_split rfl h0_ne_a.symm, hu_a, hs₄_a]
  have hcnt_other : ∀ x ∈ word35 N i j, x ≠ aStar → (word35 N i j).count x = 2 := by
    intro x hx hxa
    by_cases hx0 : x = 0
    · subst hx0
      rw [hr_eq]
      simp [List.count_append, List.count_eq_zero_of_not_mem h0_not_u,
        List.count_eq_zero_of_not_mem h0_not_s₄]
    · have hxb : x ∈ b := by
        have hx_r : x ∈ List.range N := hfa ▸ mem_firstAppearances.mpr hx
        rw [← cons_zero_range' (by omega)] at hx_r
        rcases List.mem_cons.mp hx_r with rfl | hmem
        · exact absurd rfl hx0
        · exact hmem
      have hb_x : b.count x = 1 := List.count_eq_one_of_mem hb_nd hxb
      have hs₄_x : s₄.count x = 1 := (hs₄_perm.count_eq x).trans hb_x
      have hu_x : u.count x = b.count x := by
        have hac : ([aStar] : List ℕ).count x = 0 :=
          List.count_eq_zero_of_not_mem (by simp [hxa])
        rw [← hb_split]
        simp only [u, List.count_append, hac]
        omega
      rw [hr_eq, count_two_occ_split rfl hx0, hu_x, hb_x, hs₄_x]
  have hunsort : ¬ IsSorted (phiAbaIter (N - 1) (word35 N i j)) := by
    have hphi_u : phiAba u = rev s₂ ++ rev s₃ ++ [aStar, aStar] ++ rev s₁ := by
      have hu_pfx : u = s₁ ++ ([aStar] ++ s₂ ++ [aStar] ++ s₃) := by
        simp [u, List.append_assoc]
      rw [hu_pfx, phiAba_nodup_append_disjoint hs₁_nd hs₁_disj_u,
        phiAba_two_occ ha_not_s₂ ha_not_s₃, phiAba_nodup hs₂_nd, phiAba_nodup hs₃_nd]
    have hrev_eq : rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁ = rev s₄ := by
      simp [s₄, rev_append, List.append_assoc]
    have hphi_r : phiAba (word35 N i j) =
        (rev s₂ ++ rev s₃) ++ [aStar, aStar] ++ (rev s₁ ++ rev s₄) ++ [0, 0] := by
      rw [hr_eq, phiAba_two_occ h0_not_u h0_not_s₄, hphi_u, phiAba_nodup hs₄_nd]
      simp [List.append_assoc]
    have hrs₄_len2 : 2 ≤ (rev s₄).length := by
      simp only [length_rev, hs₄_len]
      omega
    have htrunc_phi : trunc (phiAba (word35 N i j)) =
        (rev s₄ ++ rev s₄) ++ List.replicate 1 0 := by
      rw [hphi_r, trunc_mid_two_end_two _ _
        (by simp [rev_def, h0_not_s₂, h0_not_s₃])
        (by simp [rev_def, h0_not_s₁, h0_not_s₄]) h0_ne_a]
      have hassoc : (rev s₂ ++ rev s₃) ++ [aStar] ++ (rev s₁ ++ rev s₄) =
          (rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁) ++ rev s₄ := by
        simp [List.append_assoc]
      rw [hassoc, hrev_eq, trunc_double_of_nodup
        (by simpa [rev_def] using List.nodup_reverse.mpr hs₄_nd) hrs₄_len2]
      rfl
    have hstep : IsSorted (phiAbaIter (N - 1) (word35 N i j)) ↔
        IsSorted (phiAbaIter ((N - 1) - 1) ((rev s₄ ++ rev s₄) ++ List.replicate 1 0)) := by
      conv_lhs => rw [show N - 1 = ((N - 1) - 1) + 1 by omega, phiAbaIter_succ]
      rw [isSorted_phiAbaIter_trunc_iff, htrunc_phi]
    rw [hstep]
    have hnum_rs₄ : numAlphabets (rev s₄ ++ rev s₄) = N - 1 := by
      rw [numAlphabets_def]
      rw [List.toFinset_append, Finset.union_idempotent, toFinset_rev,
        List.toFinset_card_of_nodup hs₄_nd, hs₄_len]
    have hlen_rs₄2 : (rev s₄ ++ rev s₄).length ≤ 2 * (N - 1) := by
      simp only [List.length_append, length_rev, hs₄_len]
      omega
    apply (tail_unsorted_iff_double (by omega) (by omega) hnum_rs₄
      hlen_rs₄2 (by simp [rev_def, h0_not_s₄])).mpr
    have htake : (rev s₄ ++ rev s₄).take (N - 1) = rev s₄ := by
      have hrl : (rev s₄).length = N - 1 := by simp [hs₄_len]
      simp [hrl]
    rw [htake]
    exact ⟨rfl, by simpa [rev_def] using List.nodup_reverse.mpr hs₄_nd⟩
  refine ⟨hrgw, ?_, hcnt_aStar, hcnt_other⟩
  refine ⟨hnum, by omega, by rwa [hnum], ?_⟩
  have hpos : 0 < (word35 N i j).length := by omega
  refine ⟨hpos, ?_, ?_⟩
  · have h0 : (word35 N i j)[0]'hpos = 0 := by simp [hr_eq]
    rw [h0, card_indSingleton]
    exact hcnt_other 0 (by simp [hr_eq]) h0_ne_a
  · have h0 : (word35 N i j)[0]'hpos = 0 := by simp [hr_eq]
    rw [h0, indNth_singleton, hr_eq, indSingletonNth_two_occ_second h0_not_u h0_not_s₄,
      show u.length + 2 - 1 = u.length + 1 by omega, subword_two_occ_left_open]
    apply le_antisymm
    · rw [mcount_le_iff]
      intro c
      rw [card_indSingleton]
      by_cases hc0 : c = 0
      · subst hc0
        simp [List.count_eq_zero_of_not_mem h0_not_u]
      · rw [List.count_cons_of_ne (Ne.symm hc0)]
        by_cases hca : c = aStar
        · subst hca
          simp [u, List.count_append, List.count_eq_zero_of_not_mem ha_not_s₁,
            List.count_eq_zero_of_not_mem ha_not_s₂, List.count_eq_zero_of_not_mem ha_not_s₃]
        · have hac : ([aStar] : List ℕ).count c = 0 :=
            List.count_eq_zero_of_not_mem (by simp [hca])
          have hu_c : u.count c = b.count c := by
            rw [← hb_split]
            simp only [u, List.count_append, hac]
            omega
          rw [hu_c]
          exact Nat.le_trans (List.nodup_iff_count_le_one.mp hb_nd c) (by omega)
    · have hle := count_le_mcount (0 :: u) aStar
      have hu_a : (0 :: u).count aStar = 2 := by
        rw [List.count_cons_of_ne h0_ne_a]
        simp [u, List.count_append, List.count_eq_zero_of_not_mem ha_not_s₁,
          List.count_eq_zero_of_not_mem ha_not_s₂, List.count_eq_zero_of_not_mem ha_not_s₃]
      omega

private theorem word35_injOn {N : ℕ} (hN : 3 ≤ N) :
    Set.InjOn (fun p : ℕ × ℕ ↦ word35 N p.1 p.2) (orderedPairs N) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, mem_orderedPairs] at h₁ h₂
  obtain ⟨_, _, hc₁, _⟩ := word35_properties hN h₁.1 h₁.2
  obtain ⟨_, _, _, hother₂⟩ := word35_properties hN h₂.1 h₂.2
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have hmem : i₁ + 1 ∈ word35 N i₂ j₂ := by
      rw [← heq]
      exact List.count_pos_iff.mp (by omega)
    have h2 := hother₂ (i₁ + 1) hmem (by omega)
    rw [← heq] at h2
    omega
  subst hi_eq
  let b := List.range' 1 (N - 1)
  let s₁ := b.take i₁
  let aStar := i₁ + 1
  let s₂₁ := (b.drop (i₁ + 1)).take (j₁ - i₁ - 1)
  let s₃₁ := (b.drop (i₁ + 1)).drop (j₁ - i₁ - 1)
  let s₄₁ := s₁ ++ [aStar] ++ s₃₁ ++ s₂₁
  let s₂₂ := (b.drop (i₁ + 1)).take (j₂ - i₁ - 1)
  let s₃₂ := (b.drop (i₁ + 1)).drop (j₂ - i₁ - 1)
  let s₄₂ := s₁ ++ [aStar] ++ s₃₂ ++ s₂₂
  have hw₁ : word35 N i₁ j₁ =
      ([0] ++ s₁ ++ [aStar]) ++ (s₂₁ ++ aStar :: (s₃₁ ++ [0] ++ s₄₁)) := by
    change [0] ++ s₁ ++ [aStar] ++ s₂₁ ++ [aStar] ++ s₃₁ ++ [0] ++ s₄₁ = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hw₂ : word35 N i₁ j₂ =
      ([0] ++ s₁ ++ [aStar]) ++ (s₂₂ ++ aStar :: (s₃₂ ++ [0] ++ s₄₂)) := by
    change [0] ++ s₁ ++ [aStar] ++ s₂₂ ++ [aStar] ++ s₃₂ ++ [0] ++ s₄₂ = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hw₁, hw₂] at heq
  have htail := List.append_cancel_left heq
  have ha₁ : aStar ∉ s₂₁ := by
    have hsp₁ : s₁ ++ [aStar] ++ (s₂₁ ++ s₃₁) = b := split_range'_at_pair h₁.1 h₁.2
    have hnd : (s₁ ++ [aStar] ++ (s₂₁ ++ s₃₁)).Nodup := by
      rw [hsp₁]
      exact List.nodup_range'
    have hnd' := (List.nodup_append.mp (by simpa [List.append_assoc] using hnd)).2.1
    exact fun h ↦ (List.nodup_cons.mp hnd').1 (List.mem_append_left _ h)
  have ha₂ : aStar ∉ s₂₂ := by
    have hsp₂ : s₁ ++ [aStar] ++ (s₂₂ ++ s₃₂) = b := split_range'_at_pair h₂.1 h₂.2
    have hnd : (s₁ ++ [aStar] ++ (s₂₂ ++ s₃₂)).Nodup := by
      rw [hsp₂]
      exact List.nodup_range'
    have hnd' := (List.nodup_append.mp (by simpa [List.append_assoc] using hnd)).2.1
    exact fun h ↦ (List.nodup_cons.mp hnd').1 (List.mem_append_left _ h)
  obtain ⟨hs₂_eq, _⟩ := eq_of_append_cons_not_mem ha₁ ha₂ htail
  have hlen_s₂ := congrArg List.length hs₂_eq
  have hl₁ : s₂₁.length = j₁ - i₁ - 1 := by
    simp only [s₂₁, b, List.length_take, List.length_drop, List.length_range']
    omega
  have hl₂ : s₂₂.length = j₂ - i₁ - 1 := by
    simp only [s₂₂, b, List.length_take, List.length_drop, List.length_range']
    omega
  exact Prod.ext rfl (by omega)

theorem card_lemma35RGWFinset {N : ℕ} (hN : 3 ≤ N) :
    (lemma35RGWFinset N).card = N.choose 2 := by
  unfold lemma35RGWFinset
  rw [Finset.card_image_of_injOn (word35_injOn hN), card_orderedPairs]

theorem mem_lemma35RGWFinset_iff {N : ℕ} (hN : 3 ≤ N) (r : List ℕ) :
    r ∈ lemma35RGWFinset N ↔ IsRGW r ∧ IsLemma35Word N r := by
  refine ⟨?_, ?_⟩
  · intro hr
    simp only [lemma35RGWFinset, Finset.mem_image, mem_orderedPairs] at hr
    rcases hr with ⟨⟨i, j⟩, ⟨hij, hj⟩, rfl⟩
    obtain ⟨hrgw, hw, _, _⟩ := word35_properties hN hij hj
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
      obtain ⟨u, s₄, hp₁u, hp₁s₄, hr_split⟩ := split_two_occ_cons hp₁_card
      have haStar_ne : aStar ≠ p₁ := fun h ↦ by
        rw [h] at haStar_card
        omega
      have hsum_a : u.count aStar + s₄.count aStar = 3 :=
        (count_two_occ_split hr_split haStar_ne).symm.trans haStar_card
      obtain ⟨hnd_s₄_if, hnd_u_if⟩ :=
        nodup_side_of_aStar_count_one hr_split hp₁u hp₁s₄ hC0 hC1 hother
      rw [indNth_singleton, hr_split, indSingletonNth_two_occ_second hp₁u hp₁s₄,
        show u.length + 2 - 1 = u.length + 1 by omega, subword_two_occ_left_open] at hmcount
      obtain ⟨hl_m1, hr_m2⟩ :=
        lemma_3_3 (p := p₁ :: rest) (by rwa [hnum]) (by rwa [hnum])
          (by simpa [card_indSingleton] using hp₁_card)
      have hl_sub : subword (p₁ :: rest) 1 (indNth (p₁ :: rest) ({(p₁ :: rest)[0]} : Set ℕ) 2) =
          [p₁] ++ u ++ [p₁] := by
        rw [List.getElem_cons_zero, indNth_singleton, hr_split,
          indSingletonNth_two_occ_second hp₁u hp₁s₄, subword_two_occ_left_closed]
      have hr_sub : subword (p₁ :: rest) (indNth (p₁ :: rest) ({(p₁ :: rest)[0]} : Set ℕ) 2)
          (p₁ :: rest).length = p₁ :: s₄ := by
        rw [List.getElem_cons_zero, indNth_singleton, hr_split,
          indSingletonNth_two_occ_second hp₁u hp₁s₄, subword_two_occ_right_closed]
      rw [hl_sub] at hl_m1
      rw [hr_sub] at hr_m2
      have hu_le2 : u.count aStar ≤ 2 := by
        have hle := (mcount_le_iff _ 2).mp hl_m1 aStar
        rw [card_indSingleton] at hle
        simpa [List.count_append, haStar_ne.symm] using hle
      have hs₄_le2 : s₄.count aStar ≤ 2 := by
        have hle := (mcount_le_iff _ 2).mp hr_m2 aStar
        rw [card_indSingleton] at hle
        simpa [haStar_ne.symm] using hle
      have hu_a2 : u.count aStar = 2 := by
        by_contra hne2
        have hu_a1 : u.count aStar = 1 := by omega
        have hu_nd : (p₁ :: u).Nodup := List.nodup_cons.mpr ⟨hp₁u, hnd_u_if hu_a1⟩
        have hm_le1 : mcount (p₁ :: u) ≤ 1 := by
          rw [mcount_le_iff]
          intro c
          rw [card_indSingleton]
          exact List.nodup_iff_count_le_one.mp hu_nd c
        omega
      have hs₄_a1 : s₄.count aStar = 1 := by omega
      have hs₄_nd : s₄.Nodup := hnd_s₄_if hs₄_a1
      obtain ⟨s₁, s₂, s₃, has₁, has₂, has₃, hu_eq⟩ := split_two_occ_general hu_a2
      have hp₁s₁ : p₁ ∉ s₁ := fun h ↦ hp₁u (hu_eq ▸ by simp [h])
      have hp₁s₂ : p₁ ∉ s₂ := fun h ↦ hp₁u (hu_eq ▸ by simp [h])
      have hp₁s₃ : p₁ ∉ s₃ := fun h ↦ hp₁u (hu_eq ▸ by simp [h])
      have hphi_r_base : phiAba (p₁ :: rest) = phiAba u ++ phiAba s₄ ++ [p₁, p₁] := by
        rw [hr_split]
        exact phiAba_two_occ hp₁u hp₁s₄
      have hcl_p₁ : IsClumped (phiAba (p₁ :: rest)) p₁ := by
        rw [hphi_r_base, isClumped_iff_exists_replicate]
        refine ⟨phiAba u ++ phiAba s₄, [], 2, ?_, by simp, by simp⟩
        rw [List.mem_append, mem_phiAba, mem_phiAba, not_or]
        exact ⟨hp₁u, hp₁s₄⟩
      have hu_cl_contra : ∀ z ∈ u, z ≠ aStar → 2 ≤ u.count z → ¬ IsClumped (phiAba u) z := by
        intro z hzu hza hge2 hcl_u
        have hzp₁ : z ≠ p₁ := fun h ↦ hp₁u (h ▸ hzu)
        have hsum_z := (count_two_occ_split hr_split hzp₁).symm.trans
          (hother z (hr_split ▸ by simp [hzu]) hza)
        have hzs₄_not : z ∉ s₄ := List.count_eq_zero.mp (by omega)
        have hcl_tot : IsClumped (phiAba (p₁ :: rest)) z := by
          have hassoc : phiAba (p₁ :: rest) = [] ++ phiAba u ++ (phiAba s₄ ++ [p₁, p₁]) := by
            simp [hphi_r_base, List.append_assoc]
          rw [hassoc]
          exact isClumped_append_around_of_not_mem (by simp)
            (by simp [hzs₄_not, hzp₁]) hcl_u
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
      obtain ⟨hs₁_nd, hs₂_nd, hs₃_nd, hs₁_disj, hphi_u⟩ :=
        two_aStar_block_phiAba (pre := [p₁]) (post := [p₁] ++ s₄)
          (by simp [hr_split, List.append_assoc]) hu_eq has₁ has₂ has₃ hC0
          (fun c hcu hca ↦ hother c (hr_split ▸ by simp [hcu]) hca) hu_cl_contra
      have hphi_r : phiAba (p₁ :: rest) =
          (rev s₂ ++ rev s₃) ++ [aStar, aStar] ++ (rev s₁ ++ rev s₄) ++ [p₁, p₁] := by
        rw [hphi_r_base, hphi_u, phiAba_nodup hs₄_nd]
        simp [List.append_assoc]
      let q := rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁ ++ rev s₄
      have hp₁_not_q : p₁ ∉ q := by
        simp [q, rev_def, hp₁s₁, hp₁s₂, hp₁s₃, hp₁s₄, haStar_ne.symm]
      have htrunc_phi : trunc (phiAba (p₁ :: rest)) = trunc q ++ List.replicate 1 p₁ := by
        rw [hphi_r]
        have h := trunc_mid_two_end_two (rev s₂ ++ rev s₃) (rev s₁ ++ rev s₄)
          (by simp [rev_def, hp₁s₂, hp₁s₃])
          (by simp [rev_def, hp₁s₁, hp₁s₄]) haStar_ne.symm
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
          rcases hc with (((h1 | h2) | rfl) | h3) | h4
          · simp [h1]
          · simp [h2]
          · simp
          · simp [h3]
          · simp [h4]
        · rw [hr_split, hu_eq] at hcr
          simp only [q, List.mem_append, List.mem_singleton, rev_def, List.mem_reverse] at hcr ⊢
          rcases hcr with ((rfl | ((((h1 | rfl) | h2) | rfl) | h3)) | rfl) | h4
          · exact absurd rfl hcp₁
          · simp [h1]
          · simp
          · simp [h2]
          · simp
          · simp [h3]
          · exact absurd rfl hcp₁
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
      have ha_in_s₄ : aStar ∈ rev s₄ := by
        rw [rev_def, List.mem_reverse]
        exact List.count_pos_iff.mp (by omega)
      obtain ⟨m₀, hm₀, hget_m₀⟩ := List.getElem_of_mem ha_in_s₄
      let i₀ := s₂.length + s₃.length
      let j₀ := s₂.length + s₃.length + 1 + s₁.length + m₀
      have hj₀_lt : j₀ < q.length := by
        simp only [q, j₀, List.length_append, length_rev, List.length_singleton] at hm₀ ⊢
        omega
      have hi₀_lt_j₀ : i₀ < j₀ := by omega
      have hq_i₀ : q[i₀]'(lt_trans hi₀_lt_j₀ hj₀_lt) = aStar := by
        have hi₀_1 : i₀ < (rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁).length := by
          simp only [List.length_append, length_rev, List.length_singleton, i₀]
          omega
        have hi₀_2 : i₀ < (rev s₂ ++ rev s₃ ++ [aStar]).length := by
          simp only [List.length_append, length_rev, List.length_singleton, i₀]
          omega
        have hi₀_eq : (rev s₂ ++ rev s₃).length = i₀ := by
          simp only [List.length_append, length_rev, i₀]
        dsimp [q]
        rw [List.getElem_append_left hi₀_1, List.getElem_append_left hi₀_2,
          List.getElem_append_right (le_of_eq hi₀_eq)]
        simp
      have hq_j₀ : q[j₀]'hj₀_lt = aStar := by
        have hj₀_ge : (rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁).length ≤ j₀ := by
          simp only [List.length_append, length_rev, List.length_singleton, j₀]
          omega
        dsimp [q]
        rw [List.getElem_append_right hj₀_ge]
        have hsub : j₀ - (rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁).length = m₀ := by
          simp only [List.length_append, length_rev, List.length_singleton, j₀]
          omega
        simp only [hsub]
        exact hget_m₀
      have hj₀_shift :=
        eq_shift_of_double_nodup hq_vv htq_nd hv_len hi₀_lt_j₀ hj₀_lt (hq_i₀.trans hq_j₀.symm)
      have hs₂₃_bound : s₂.length + s₃.length < N - 1 := by
        simp only [length_rev] at hm₀
        simp only [q, List.length_append, length_rev, List.length_singleton] at hq_len
        omega
      have hs₄_len : s₄.length = N - 1 := by
        have hs₄_sub : s₄.toFinset ⊆ (p₁ :: rest).toFinset.erase p₁ := by
          intro c hc
          have hcm := List.mem_toFinset.mp hc
          exact Finset.mem_erase.mpr ⟨fun h ↦ hp₁s₄ (h ▸ hcm), hr_split ▸ by simp [hcm]⟩
        have hs₄_le : s₄.length ≤ N - 1 := by
          rw [← List.toFinset_card_of_nodup hs₄_nd]
          have hle := Finset.card_le_card hs₄_sub
          rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)] at hle
          have hbd : numAlphabets (p₁ :: rest) - 1 ≤ N - 1 := by omega
          exact le_trans hle hbd
        by_contra hne_len
        have hlt_card : s₄.toFinset.card < ((p₁ :: rest).toFinset.erase p₁).card := by
          rw [List.toFinset_card_of_nodup hs₄_nd,
            Finset.card_erase_of_mem (List.mem_toFinset.mpr List.mem_cons_self)]
          change s₄.length < numAlphabets (p₁ :: rest) - 1
          omega
        obtain ⟨c, hc_er, hc_not_s₄_fin⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
        have hc_not_s₄ : c ∉ s₄ := fun h ↦ hc_not_s₄_fin (List.mem_toFinset.mpr h)
        have hcp₁ : c ≠ p₁ := (Finset.mem_erase.mp hc_er).1
        have hcr : c ∈ p₁ :: rest := List.mem_toFinset.mp (Finset.mem_erase.mp hc_er).2
        have hca : c ≠ aStar := fun h ↦ hc_not_s₄ (h ▸ List.count_pos_iff.mp (by omega))
        have hac : ([aStar] : List ℕ).count c = 0 :=
          List.count_eq_zero_of_not_mem (by simp [hca])
        have hu_c2 : u.count c = 2 := by
          have hsum_c := (count_two_occ_split hr_split hcp₁).symm.trans (hother c hcr hca)
          have hs₄_0 : s₄.count c = 0 := List.count_eq_zero_of_not_mem hc_not_s₄
          omega
        have hc_not_s₁ : c ∉ s₁ := by
          intro hcs₁
          have hdis := hs₁_disj c hcs₁
          rw [List.mem_append, not_or] at hdis
          have hs₁_1 : s₁.count c ≤ 1 := List.nodup_iff_count_le_one.mp hs₁_nd c
          simp only [hu_eq, List.count_append, hac,
            List.count_eq_zero_of_not_mem hdis.1, List.count_eq_zero_of_not_mem hdis.2] at hu_c2
          omega
        have hs₂_c1 : c ∈ rev s₂ := by
          rw [rev_def, List.mem_reverse]
          have hs₃_1 : s₃.count c ≤ 1 := List.nodup_iff_count_le_one.mp hs₃_nd c
          simp only [hu_eq, List.count_append, hac,
            List.count_eq_zero_of_not_mem hc_not_s₁] at hu_c2
          exact List.count_pos_iff.mp (by omega)
        have hs₃_c1 : c ∈ rev s₃ := by
          rw [rev_def, List.mem_reverse]
          have hs₂_1 : s₂.count c ≤ 1 := List.nodup_iff_count_le_one.mp hs₂_nd c
          simp only [hu_eq, List.count_append, hac,
            List.count_eq_zero_of_not_mem hc_not_s₁] at hu_c2
          exact List.count_pos_iff.mp (by omega)
        obtain ⟨k₁, hk₁, hgk₁⟩ := List.getElem_of_mem hs₂_c1
        obtain ⟨k₂, hk₂, hgk₂⟩ := List.getElem_of_mem hs₃_c1
        let idx₂ := s₂.length + k₂
        have hidx_lt : k₁ < idx₂ := by
          simp only [length_rev] at hk₁
          omega
        have hidx₂_lt : idx₂ < q.length := by
          simp only [q, idx₂, List.length_append, length_rev, List.length_singleton] at hk₂ ⊢
          omega
        have hq_idx₁ : q[k₁]'(lt_trans hidx_lt hidx₂_lt) = c := by
          have hl1 : k₁ < (rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁).length := by
            simp only [List.length_append, length_rev, List.length_singleton] at hk₁ ⊢
            omega
          have hl2 : k₁ < (rev s₂ ++ rev s₃ ++ [aStar]).length := by
            simp only [List.length_append, length_rev, List.length_singleton] at hk₁ ⊢
            omega
          have hl3 : k₁ < (rev s₂ ++ rev s₃).length := by
            simp only [List.length_append, length_rev] at hk₁ ⊢
            omega
          dsimp [q]
          rw [List.getElem_append_left hl1, List.getElem_append_left hl2,
            List.getElem_append_left hl3, List.getElem_append_left hk₁]
          exact hgk₁
        have hq_idx₂ : q[idx₂]'hidx₂_lt = c := by
          have hr1 : idx₂ < (rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁).length := by
            simp only [List.length_append, length_rev, List.length_singleton, idx₂] at hk₂ ⊢
            omega
          have hr2 : idx₂ < (rev s₂ ++ rev s₃ ++ [aStar]).length := by
            simp only [List.length_append, length_rev, List.length_singleton, idx₂] at hk₂ ⊢
            omega
          have hr3 : idx₂ < (rev s₂ ++ rev s₃).length := by
            simp only [List.length_append, length_rev, idx₂] at hk₂ ⊢
            omega
          dsimp [q]
          rw [List.getElem_append_left hr1, List.getElem_append_left hr2,
            List.getElem_append_left hr3, List.getElem_append_right (by simp [idx₂])]
          simpa [idx₂] using hgk₂
        have hshift := eq_shift_of_double_nodup hq_vv htq_nd hv_len hidx_lt hidx₂_lt
          (hq_idx₁.trans hq_idx₂.symm)
        simp only [length_rev] at hk₁ hk₂
        omega
      have hhead_len : (rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁).length = N - 1 := by
        simp only [q, List.length_append, length_rev, List.length_singleton] at hq_len ⊢
        omega
      have hv_eq_head : v = rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁ := by
        have htake : q.take (N - 1) = rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁ := by
          dsimp only [q]
          rw [← hhead_len, List.take_left]
        rw [← htake, ← htq_eq_q]
      have hrev_tail : rev s₂ ++ rev s₃ ++ [aStar] ++ rev s₁ = rev s₄ := by
        have heq_q : v ++ rev s₄ = v ++ v := by
          simpa [q, hv_eq_head, List.append_assoc] using hq_vv
        exact hv_eq_head.symm.trans (List.append_cancel_left heq_q).symm
      have hs₄_decomp : s₁ ++ [aStar] ++ s₃ ++ s₂ = s₄ := by
        simpa [rev_append, List.append_assoc] using congrArg rev hrev_tail
      have hb_ord_nd : (s₁ ++ [aStar] ++ s₂ ++ s₃).Nodup := by
        have hp23 : (s₂ ++ s₃).Perm (s₃ ++ s₂) := List.perm_append_comm
        have hp1 : (s₁ ++ [aStar] ++ (s₂ ++ s₃)).Perm (s₁ ++ [aStar] ++ (s₃ ++ s₂)) :=
          List.Perm.append_left _ hp23
        have hp_s₄ : (s₁ ++ [aStar] ++ s₂ ++ s₃).Perm s₄ := by
          simpa [← hs₄_decomp, List.append_assoc] using hp1
        exact hp_s₄.nodup_iff.mpr hs₄_nd
      have hp₁_not_ord : p₁ ∉ s₁ ++ [aStar] ++ s₂ ++ s₃ := by
        simp [hp₁s₁, hp₁s₂, hp₁s₃, haStar_ne.symm]
      have hfa_r : firstAppearances (p₁ :: rest) = p₁ :: (s₁ ++ [aStar] ++ s₂ ++ s₃) := by
        rw [hr_split, hu_eq]
        exact firstAppearances_two_aStar_left
          (List.nodup_cons.mpr ⟨hp₁_not_ord, hb_ord_nd⟩) hs₄_decomp
      have hps_range : p₁ :: (s₁ ++ [aStar] ++ s₂ ++ s₃) = List.range N := by
        rw [← hfa_r, firstAppearances_of_isRGW hrgw, hnum]
      rw [← cons_zero_range' (by omega)] at hps_range
      rcases List.cons.inj hps_range with ⟨hp₁_zero, hs_range⟩
      subst hp₁_zero
      let i := s₁.length
      let j := s₁.length + 1 + s₂.length
      have hj_lt : j < N := by
        have hl := congrArg List.length hs_range
        simp only [List.length_append, List.length_singleton, List.length_range'] at hl
        omega
      have hij : i < j := by omega
      have ha_val : aStar = i + 1 := by
        have hi_lt_comb : i < (s₁ ++ [aStar] ++ s₂ ++ s₃).length := by
          simp only [List.length_append, List.length_singleton, i]
          omega
        have hget : (s₁ ++ [aStar] ++ s₂ ++ s₃)[i]'hi_lt_comb = i + 1 := by
          simp only [hs_range, List.getElem_range']
          omega
        have hlt1 : i < (s₁ ++ [aStar] ++ s₂).length := by
          simp only [List.length_append, List.length_singleton, i]
          omega
        have hlt2 : i < (s₁ ++ [aStar]).length := by simp [i]
        rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2,
          List.getElem_append_right (le_refl _)] at hget
        simpa [i] using hget
      have hs₁_take : s₁ = (List.range' 1 (N - 1)).take i := by
        rw [← hs_range]
        have hassoc : s₁ ++ [aStar] ++ s₂ ++ s₃ = s₁ ++ ([aStar] ++ s₂ ++ s₃) := by
          simp [List.append_assoc]
        rw [hassoc, List.take_left' rfl]
      have hdrop_s : (List.range' 1 (N - 1)).drop (i + 1) = s₂ ++ s₃ := by
        rw [← hs_range]
        have hassoc : s₁ ++ [aStar] ++ s₂ ++ s₃ = (s₁ ++ [aStar]) ++ (s₂ ++ s₃) := by
          simp [List.append_assoc]
        have hlen_sa : (s₁ ++ [aStar]).length = i + 1 := by simp [i]
        rw [hassoc, ← hlen_sa, List.drop_left]
      have hs₂_take : s₂ = ((List.range' 1 (N - 1)).drop (i + 1)).take (j - i - 1) := by
        rw [hdrop_s, show j - i - 1 = s₂.length by omega, List.take_left]
      have hs₃_drop : s₃ = ((List.range' 1 (N - 1)).drop (i + 1)).drop (j - i - 1) := by
        rw [hdrop_s, show j - i - 1 = s₂.length by omega, List.drop_left]
      simp only [lemma35RGWFinset, Finset.mem_image, mem_orderedPairs]
      refine ⟨(i, j), ⟨hij, hj_lt⟩, ?_⟩
      change word35 N i j = 0 :: rest
      unfold word35
      dsimp only
      rw [← hs₁_take, ← hs₂_take, ← hs₃_drop, ← ha_val, hs₄_decomp, hr_split, hu_eq]
      simp only [List.append_assoc]

/-- **Lemma 3.5** (`proofs.tex`, lines 50–52):
For fixed $N \ge 3$ over an infinite alphabet `A`, the number of inequivalent set partitions `p`
with $N(p) = N$, $|p| = 2N(p) + 1$, $\phi_{aba}^{N(p)-1}(p)$ unsorted, and
$|\mathrm{ind}_p(p_1)| = \mathrm{mcount}(p_{[1:\mathrm{ind}_p^2(p_1)-1]}) = 2$ is
$\binom{N}{2}$. -/
theorem lemma_3_5 [Infinite A] {N : ℕ} (hN : 3 ≤ N) :
    Nat.card { q : Quotient (wordEquivSetoid A) //
      OnWordClass (IsLemma35Word (A := A) N) isLemma35Word_of_wordEquiv q } = N.choose 2 := by
  rw [natCard_quotient_eq_finset_rgw (IsLemma35Word (A := A) N) isLemma35Word_of_wordEquiv
    (IsLemma35Word (A := ℕ) N)
    (fun r ↦ isLemma35Word_map_injective (Infinite.natEmbedding A).injective N r)
    (lemma35RGWFinset N) (mem_lemma35RGWFinset_iff hN)]
  exact card_lemma35RGWFinset hN

/-- The canonical RGW sets of **Lemmas 3.4** and **3.5** are disjoint for every $N \ge 3$: in
`word34 N i₁ j₁`, the second occurrence of `0` lies at 0-based index `N`, whereas in
`word35 N i₂ j₂`, it lies at 0-based index `N + 1`. -/
theorem disjoint_lemma34_lemma35 {N : ℕ} (hN : 3 ≤ N) :
    Disjoint (lemma34RGWFinset N) (lemma35RGWFinset N) := by
  rw [Finset.disjoint_left]
  intro r hr34 hr35
  simp only [lemma34RGWFinset_def, lemma35RGWFinset, Finset.mem_image,
    mem_orderedPairs] at hr34 hr35
  rcases hr34 with ⟨⟨i₁, j₁⟩, ⟨hij₁, hj₁⟩, rfl⟩
  rcases hr35 with ⟨⟨i₂, j₂⟩, ⟨hij₂, hj₂⟩, heq⟩
  let b := List.range' 1 (N - 1)
  let s₂₁ := b.take i₁
  let s₄₁ := (b.drop (i₁ + 1)).take (j₁ - i₁ - 1)
  let s₃₁ := (b.drop (i₁ + 1)).drop (j₁ - i₁ - 1)
  let u₁ := s₂₁ ++ [i₁ + 1] ++ s₃₁ ++ [i₁ + 1] ++ s₄₁
  have hw34 : word34 N i₁ j₁ = ([0] ++ b) ++ (0 :: u₁) := by
    change [0] ++ b ++ [0] ++ s₂₁ ++ [i₁ + 1] ++ s₃₁ ++ [i₁ + 1] ++ s₄₁ = _
    simp only [u₁, List.append_assoc, List.cons_append, List.nil_append]
  let s₁₂ := b.take i₂
  let s₂₂ := (b.drop (i₂ + 1)).take (j₂ - i₂ - 1)
  let s₃₂ := (b.drop (i₂ + 1)).drop (j₂ - i₂ - 1)
  let u₂ := s₁₂ ++ [i₂ + 1] ++ s₂₂ ++ [i₂ + 1] ++ s₃₂
  let s₄₂ := s₁₂ ++ [i₂ + 1] ++ s₃₂ ++ s₂₂
  have hw35 : word35 N i₂ j₂ = ([0] ++ u₂) ++ ([0] ++ s₄₂) := by
    change [0] ++ s₁₂ ++ [i₂ + 1] ++ s₂₂ ++ [i₂ + 1] ++ s₃₂ ++ [0] ++ s₄₂ = _
    simp only [u₂, List.append_assoc]
  have hb_len : ([0] ++ b).length = N := by
    simp only [b, List.length_append, List.length_singleton, List.length_range']
    omega
  have hu₂_len : u₂.length = N := by
    have hsp : s₁₂ ++ [i₂ + 1] ++ (s₂₂ ++ s₃₂) = b := split_range'_at_pair hij₂ hj₂
    have hbl := congrArg List.length hsp
    simp only [b, List.length_append, List.length_singleton, List.length_range'] at hbl
    simp only [u₂, List.length_append, List.length_singleton]
    omega
  have hN_lt34 : N < (word34 N i₁ j₁).length := by
    rw [hw34]
    simp only [List.length_append, hb_len, List.length_cons]
    omega
  have hget34 : (word34 N i₁ j₁)[N]'hN_lt34 = 0 := by
    simp only [hw34]
    rw [List.getElem_append_right (le_of_eq hb_len)]
    simp only [hb_len, Nat.sub_self, List.getElem_cons_zero]
  have hN_lt35 : N < (word35 N i₂ j₂).length := by
    rw [heq]
    exact hN_lt34
  have h0_not_u₂ : 0 ∉ u₂ := by
    have hsp : s₁₂ ++ [i₂ + 1] ++ (s₂₂ ++ s₃₂) = b := split_range'_at_pair hij₂ hj₂
    have h0_not_b : 0 ∉ b := by simp [b]
    have h0_s₁ : 0 ∉ s₁₂ := fun h ↦ h0_not_b (hsp ▸ by simp [h])
    have h0_s₂ : 0 ∉ s₂₂ := fun h ↦ h0_not_b (hsp ▸ by simp [h])
    have h0_s₃ : 0 ∉ s₃₂ := fun h ↦ h0_not_b (hsp ▸ by simp [h])
    simp [u₂, h0_s₁, h0_s₂, h0_s₃]
  have hget35_mem : (word35 N i₂ j₂)[N]'hN_lt35 ∈ u₂ := by
    simp only [hw35]
    have hlt : N < ([0] ++ u₂).length := by
      simp only [List.length_append, List.length_singleton, hu₂_len]
      omega
    have hge1 : ([0] : List ℕ).length ≤ N := by
      simp only [List.length_singleton]
      omega
    rw [List.getElem_append_left hlt, List.getElem_append_right hge1]
    exact List.getElem_mem _
  have hget_eq : (word35 N i₂ j₂)[N]'hN_lt35 = 0 := by
    simp only [heq]
    exact hget34
  exact h0_not_u₂ (hget_eq ▸ hget35_mem)

/-- Combining **Lemmas 3.2, 3.3, 3.4, and 3.5**: every canonical RGW `r` with $N(r) = N \ge 3$,
$|r| = 2N + 1$, $\phi_{aba}^{N-1}(r)$ unsorted, and $|\mathrm{ind}_r(r_1)| = 2$ belongs to
`lemma34RGWFinset N ∪ lemma35RGWFinset N`. -/
theorem mem_lemma34_or_lemma35_of_count_first_two {N : ℕ} (hN : 3 ≤ N) {r : List ℕ}
    (hrgw : IsRGW r) (hnum : numAlphabets r = N) (hlen : r.length = 2 * N + 1)
    (hunsort : ¬ IsSorted (phiAbaIter (N - 1) r))
    (hp₁ : (indSingleton r (r[0]'(by omega))).card = 2) :
    r ∈ lemma34RGWFinset N ∪ lemma35RGWFinset N := by
  obtain ⟨aStar, ⟨_, haStar_card, _⟩, _⟩ := lemma_3_2 (by rwa [hnum]) (by rwa [hnum])
  obtain ⟨hl_m1, hr_m2⟩ := lemma_3_3 (by rwa [hnum]) (by rwa [hnum]) hp₁
  rw [card_indSingleton] at haStar_card hp₁
  cases r with
  | nil => simp at hlen
  | cons p₁ rest =>
    simp only [List.getElem_cons_zero] at hp₁ hl_m1 hr_m2
    obtain ⟨s₁, s₂, hp₁s₁, hp₁s₂, hr_split⟩ := split_two_occ_cons hp₁
    have haStar_ne : aStar ≠ p₁ := fun h ↦ by
      rw [h] at haStar_card
      omega
    have hsum_a : s₁.count aStar + s₂.count aStar = 3 :=
      (count_two_occ_split hr_split haStar_ne).symm.trans haStar_card
    rw [indNth_singleton, hr_split, indSingletonNth_two_occ_second hp₁s₁ hp₁s₂,
      subword_two_occ_left_closed] at hl_m1
    rw [indNth_singleton, hr_split, indSingletonNth_two_occ_second hp₁s₁ hp₁s₂,
      subword_two_occ_right_closed] at hr_m2
    have hs₁_le2 : s₁.count aStar ≤ 2 := by
      have hle := (mcount_le_iff _ 2).mp hl_m1 aStar
      rw [card_indSingleton] at hle
      simpa [List.count_append, haStar_ne.symm] using hle
    have hs₂_le2 : s₂.count aStar ≤ 2 := by
      have hle := (mcount_le_iff _ 2).mp hr_m2 aStar
      rw [card_indSingleton] at hle
      simpa [haStar_ne.symm] using hle
    by_cases hs₂_2 : s₂.count aStar = 2
    · apply Finset.mem_union_left
      rw [mem_lemma34RGWFinset_iff hN]
      refine ⟨hrgw, hnum, by omega, by rwa [hnum], List.length_pos_of_ne_nil (by simp), ?_, ?_⟩
      · simpa [card_indSingleton] using hp₁
      · rw [List.getElem_cons_zero, indNth_singleton, hr_split,
          indSingletonNth_two_occ_second hp₁s₁ hp₁s₂, subword_two_occ_right_open]
        apply le_antisymm
        · rw [mcount_le_iff]
          intro c
          have hle := (mcount_le_iff _ 2).mp hr_m2 c
          rw [card_indSingleton] at hle ⊢
          have hc_le : s₂.count c ≤ (p₁ :: s₂).count c := by simp [List.count_cons]
          exact le_trans hc_le hle
        · have hle := count_le_mcount s₂ aStar
          omega
    · have hs₁_2 : s₁.count aStar = 2 := by omega
      apply Finset.mem_union_right
      rw [mem_lemma35RGWFinset_iff hN]
      refine ⟨hrgw, hnum, by omega, by rwa [hnum], List.length_pos_of_ne_nil (by simp), ?_, ?_⟩
      · simpa [card_indSingleton] using hp₁
      · rw [List.getElem_cons_zero, indNth_singleton, hr_split,
          indSingletonNth_two_occ_second hp₁s₁ hp₁s₂,
          show s₁.length + 2 - 1 = s₁.length + 1 by omega, subword_two_occ_left_open]
        apply le_antisymm
        · rw [mcount_le_iff]
          intro c
          have hle := (mcount_le_iff _ 2).mp hl_m1 c
          rw [card_indSingleton] at hle ⊢
          have hc_le : (p₁ :: s₁).count c ≤ ([p₁] ++ s₁ ++ [p₁]).count c := by
            simp [List.count_append, List.count_cons]
          exact le_trans hc_le hle
        · have hle := count_le_mcount (p₁ :: s₁) aStar
          have ha_c : (p₁ :: s₁).count aStar = 2 := by
            rw [List.count_cons_of_ne haStar_ne.symm, hs₁_2]
          omega

end Lemma35Proof

end Papers.arxiv_2403_05113
