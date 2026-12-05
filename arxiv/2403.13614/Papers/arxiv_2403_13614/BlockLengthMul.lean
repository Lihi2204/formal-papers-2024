module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Won Cho, Victoria Gould, Nik Ruškuc,
   Dandan Yang, "Graph products of residually finite monoids are residually finite",
   arXiv:2403.13614, https://arxiv.org/abs/2403.13614, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.07.057. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13614.BlockLength

/-!
# Right Multiplication and Block Length in Graph Products of Monoids

This module formalizes syllable-deletion and replacement stability of left Foata normal forms and
the behavior of block length `\ell_\Gamma` under right multiplication by a single vertex syllable,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_13614.isReducedWord_eraseIdx_of_adj_suffix`.
- `Papers.arxiv_2403_13614.isLFNF_dropLast`,
  `Papers.arxiv_2403_13614.isLFNF_eraseIdx_block`,
  `Papers.arxiv_2403_13614.isLFNF_replace_block`.
- `Papers.arxiv_2403_13614.blockLength_one_mul_of_ne_one`,
  `Papers.arxiv_2403_13614.isLFNF_append_singleton_of_not_pairwise`,
  `Papers.arxiv_2403_13614.blockLength_mul_of_eq_succ_iff`.
- `Papers.arxiv_2403_13614.blockLength_mul_of_eq_pred_iff`,
  `Papers.arxiv_2403_13614.isLFNF_dropLast_of_blockLength_mul_of_eq_pred`,
  `Papers.arxiv_2403_13614.blockLength_mul_of_eq_self`.
- `Papers.arxiv_2403_13614.blockLength_mul_of_le_succ`,
  `Papers.arxiv_2403_13614.blockLength_mul_of_le_iff_of_ne_one`.

## Source correspondence

- `main.tex`, Section 3 (`Block length`, Lemma 3.4 – Corollary 3.8):
  - `\label{key3}`: `isReducedWord_eraseIdx_of_adj_suffix`.
  - `\label{key4}`: `isLFNF_dropLast`, `isLFNF_eraseIdx_block`, `isLFNF_replace_block`.
  - `\label{key2}`: `blockLength_one_mul_of_ne_one`,
    `isLFNF_append_singleton_of_not_pairwise`, `blockLength_mul_of_eq_succ_iff`.
  - `\label{lem:k,k-1}`: `blockLength_mul_of_eq_pred_iff`,
    `isLFNF_dropLast_of_blockLength_mul_of_eq_pred`, `blockLength_mul_of_eq_self`.
  - `\label{key6}`: `blockLength_mul_of_le_succ`, `blockLength_mul_of_le_iff_of_ne_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13614

open SimpleGraph SimpleGraph.MonoidGraphProduct

section Helpers

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, One (M v)]

private lemma isCompleteBlock_cons_iff'' {s : Syllable M} {b : List (Syllable M)} :
    IsCompleteBlock Γ (s :: b) ↔ IsCompleteBlock Γ b ∧ ∀ v ∈ wordSupport b, Γ.Adj s.1 v := by
  classical
  refine ⟨fun h ↦ ⟨h.of_sublist (List.sublist_cons_self s b), fun v hv ↦ ?_⟩, fun ⟨hb, hadj⟩ ↦ ?_⟩
  · rcases mem_wordSupport_iff.mp hv with ⟨t, ht, rfl⟩
    have hne : s.1 ≠ t.1 := fun heq ↦
      (List.nodup_cons.mp h.nodup_fst).1 (heq ▸ List.mem_map_of_mem ht)
    exact h.pairwise_adj (mem_wordSupport_iff.mpr ⟨s, List.mem_cons_self, rfl⟩)
      (mem_wordSupport_iff.mpr ⟨t, List.mem_cons_of_mem s ht, rfl⟩) hne
  · rw [isCompleteBlock_iff_clique_and_nodup] at hb ⊢
    have hnotmem : s.1 ∉ b.map Sigma.fst := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨t, ht, htv⟩
      exact Γ.loopless.irrefl s.1 (htv ▸ hadj t.1 (mem_wordSupport_iff.mpr ⟨t, ht, rfl⟩))
    refine ⟨fun u hu v hv huv ↦ ?_, List.nodup_cons.mpr ⟨hnotmem, hb.2⟩⟩
    have hsupp : wordSupport (s :: b) = insert s.1 (wordSupport b) := by
      ext w; simp [mem_wordSupport_iff, eq_comm]
    rw [hsupp, Finset.coe_insert, Set.mem_insert_iff] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact (huv rfl).elim
    · exact hadj v hv
    · exact (hadj u hu).symm
    · exact hb.1 hu hv huv

private lemma isCompleteBlock_append_singleton_iff' {b : List (Syllable M)} {s : Syllable M} :
    IsCompleteBlock Γ (b ++ [s]) ↔ IsCompleteBlock Γ b ∧ ∀ v ∈ wordSupport b, Γ.Adj s.1 v := by
  have hsupp : wordSupport b.reverse = wordSupport b := by ext v; simp [mem_wordSupport_iff]
  rw [← isCompleteBlock_reverse_iff, List.reverse_append, List.reverse_singleton,
    List.singleton_append, isCompleteBlock_cons_iff'', isCompleteBlock_reverse_iff, hsupp]

private lemma wordSupport_eq_of_map_fst_eq' {W₁ W₂ : List (Syllable M)}
    (hmap : W₁.map Sigma.fst = W₂.map Sigma.fst) : wordSupport W₁ = wordSupport W₂ := by
  ext v; simp only [mem_wordSupport_iff]
  refine ⟨fun ⟨s, hs, hv⟩ ↦ ?_, fun ⟨s, hs, hv⟩ ↦ ?_⟩
  · obtain ⟨t, ht, htv⟩ := List.mem_map.mp (hmap ▸ List.mem_map_of_mem hs)
    exact ⟨t, ht, htv.trans hv⟩
  · obtain ⟨t, ht, htv⟩ := List.mem_map.mp (hmap.symm ▸ List.mem_map_of_mem hs)
    exact ⟨t, ht, htv.trans hv⟩

private lemma isReducedWord_of_map_fst_eq {W₁ W₂ : List (Syllable M)}
    (hmap : W₁.map Sigma.fst = W₂.map Sigma.fst) (hW₁ : IsReducedWord Γ W₁) :
    IsReducedWord Γ W₂ := by
  intro i j hij hv
  have hlen : W₁.length = W₂.length := by simpa using congrArg List.length hmap
  let i₁ : Fin W₁.length := ⟨i.1, hlen.symm ▸ i.2⟩
  let j₁ : Fin W₁.length := ⟨j.1, hlen.symm ▸ j.2⟩
  have hi : (W₁[i₁]).1 = (W₂[i]).1 := by
    have h := congrArg (fun l : List V ↦ l[i.1]?) hmap
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem i₁.2, List.getElem?_eq_getElem i.2] at h
    exact Option.some.inj h
  have hj : (W₁[j₁]).1 = (W₂[j]).1 := by
    have h := congrArg (fun l : List V ↦ l[j.1]?) hmap
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem j₁.2, List.getElem?_eq_getElem j.2] at h
    exact Option.some.inj h
  obtain ⟨k₁, hik, hkj, hnotadj⟩ := hW₁ i₁ j₁ hij (by rw [hi, hj, hv])
  let k : Fin W₂.length := ⟨k₁.1, hlen ▸ k₁.2⟩
  have hk : (W₁[k₁]).1 = (W₂[k]).1 := by
    have h := congrArg (fun l : List V ↦ l[k₁.1]?) hmap
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem k₁.2, List.getElem?_eq_getElem k.2] at h
    exact Option.some.inj h
  exact ⟨k, hik, hkj, by rwa [← hi, ← hk]⟩

private lemma isCompleteBlock_of_map_fst_eq' {b₁ b₂ : List (Syllable M)}
    (hmap : b₁.map Sigma.fst = b₂.map Sigma.fst) (hb₁ : IsCompleteBlock Γ b₁) :
    IsCompleteBlock Γ b₂ := by
  rw [isCompleteBlock_iff_clique_and_nodup] at hb₁ ⊢
  exact ⟨wordSupport_eq_of_map_fst_eq' hmap ▸ hb₁.1, hmap ▸ hb₁.2⟩

private lemma shuffleEquiv_eraseIdx_append_getElem_of_isCompleteBlock' {b : List (Syllable M)}
    (hb : IsCompleteBlock Γ b) (idx : Fin b.length) :
    ShuffleEquiv Γ b (b.eraseIdx idx.1 ++ [b[idx]]) := by
  have hsplit : b = b.take idx.1 ++ b[idx] :: b.drop (idx.1 + 1) := by simp [List.take_append_drop]
  have hadj : ∀ a ∈ b.drop (idx.1 + 1), Γ.Adj (b[idx]).1 a.1 := fun a ha ↦ by
    have hne : a.1 ≠ (b[idx]).1 := fun heq ↦ by
      have hnd := hb.nodup_fst
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnd
      exact (List.nodup_cons.mp hnd.2.1).1 (heq ▸ List.mem_map_of_mem ha)
    exact hb.pairwise_adj (mem_wordSupport_iff.mpr ⟨b[idx], List.getElem_mem idx.2, rfl⟩)
      (mem_wordSupport_iff.mpr ⟨a, List.mem_of_mem_drop ha, rfl⟩) hne.symm
  conv_lhs => rw [hsplit]
  rw [List.eraseIdx_eq_take_drop_succ, List.append_assoc]
  simpa using (shuffleEquiv_cons_append_of_adj b[idx] [] hadj).append_left (b.take idx.1)

private lemma shuffleEquiv_getElem_cons_eraseIdx_of_isCompleteBlock' {b : List (Syllable M)}
    (hb : IsCompleteBlock Γ b) (idx : Fin b.length) :
    ShuffleEquiv Γ b (b[idx] :: b.eraseIdx idx.1) := by
  have hsplit : b = b.take idx.1 ++ b[idx] :: b.drop (idx.1 + 1) := by simp [List.take_append_drop]
  have hadj : ∀ a ∈ b.take idx.1, Γ.Adj (b[idx]).1 a.1 := fun a ha ↦ by
    have hne : a.1 ≠ (b[idx]).1 := fun heq ↦ by
      have hnd := hb.nodup_fst
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnd
      exact hnd.2.2 a.1 (List.mem_map_of_mem ha) (b[idx]).1 List.mem_cons_self heq
    exact hb.pairwise_adj (mem_wordSupport_iff.mpr ⟨b[idx], List.getElem_mem idx.2, rfl⟩)
      (mem_wordSupport_iff.mpr ⟨a, List.mem_of_mem_take ha, rfl⟩) hne.symm
  conv_lhs => rw [hsplit]
  rw [List.eraseIdx_eq_take_drop_succ]
  exact (shuffleEquiv_cons_append_of_adj b[idx] (b.drop (idx.1 + 1)) hadj).symm

private lemma pairwise_insert_iff_of_pairwise {s : Finset V} {v : V}
    (hs : (s : Set V).Pairwise Γ.Adj) :
    (insert v (s : Set V)).Pairwise Γ.Adj ↔ ∀ β ∈ s, β ≠ v → Γ.Adj v β := by
  refine ⟨fun h β hβ hne ↦ h (Set.mem_insert v _)
    (Set.mem_insert_of_mem v (Finset.mem_coe.mpr hβ)) hne.symm, fun hall a ha b hb hab ↦ ?_⟩
  rcases Set.mem_insert_iff.mp ha with rfl | ha' <;> rcases Set.mem_insert_iff.mp hb with rfl | hb'
  · exact (hab rfl).elim
  · exact hall b (Finset.mem_coe.mp hb') hab.symm
  · exact (hall a (Finset.mem_coe.mp ha') hab).symm
  · exact hs ha' hb' hab

private lemma not_pairwise_insert_iff_of_pairwise {s : Finset V} {v : V}
    (hs : (s : Set V).Pairwise Γ.Adj) :
    ¬ (insert v (s : Set V)).Pairwise Γ.Adj ↔ ∃ β ∈ s, β ≠ v ∧ ¬ Γ.Adj v β := by
  rw [pairwise_insert_iff_of_pairwise hs]; push Not; rfl

end Helpers

section MonoidHelpers

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

private lemma of_syllable_eq' (s : Syllable M) {v : V} (hv : s.1 = v) :
    of Γ M s.1 s.2.1 = of Γ M v (hv ▸ s.2.1) := by
  obtain ⟨vb, yb, _⟩ := s
  dsimp only at hv ⊢
  subst hv
  rfl

private lemma of_getElem_eq' {b : List (Syllable M)} (idx : Fin b.length)
    {v : V} (hv : (b[idx]).1 = v) :
    of Γ M (b[idx]).1 (b[idx]).2.1 = of Γ M v (hv ▸ (b[idx]).2.1) :=
  of_syllable_eq' (b[idx]) hv

private lemma eq_singleton_of_eraseIdx_eq_nil {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length)
    (he : l.eraseIdx k = []) : l = [l[k]] := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hk
  · have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl
  · simp at he

private lemma syllable_eq_mk_of_fst_eq (s : Syllable M) {v : V} (hv : s.1 = v) :
    ∃ (y : M v) (hy : y ≠ 1), y = (hv ▸ s.2.1) ∧ s = ⟨v, ⟨y, hy⟩⟩ := by
  obtain ⟨vs, ys, hys⟩ := s
  dsimp only at hv
  subst hv
  exact ⟨ys, hys, rfl, rfl⟩

private lemma evalWord_split_eraseIdx_mul (pre mid suf : List (Syllable M))
    (hmid : IsCompleteBlock Γ mid) (idx : Fin mid.length)
    (hadj_suf : ∀ a ∈ suf, Γ.Adj (mid[idx]).1 a.1)
    {v : V} (hv : (mid[idx]).1 = v) (x : M v) :
    evalWord Γ (pre ++ mid ++ suf) * of Γ M v x =
      evalWord Γ (pre ++ mid.eraseIdx idx.1 ++ suf) * of Γ M v ((hv ▸ (mid[idx]).2.1) * x) := by
  have hsh_mid := shuffleEquiv_eraseIdx_append_getElem_of_isCompleteBlock' hmid idx
  have hsh_comm := shuffleEquiv_cons_append_of_adj mid[idx] [] hadj_suf
  simp only [List.append_nil] at hsh_comm
  have hcomm : of Γ M (mid[idx]).1 (mid[idx]).2.1 * evalWord Γ suf =
      evalWord Γ suf * of Γ M (mid[idx]).1 (mid[idx]).2.1 := by
    have h := hsh_comm.evalWord_eq
    simp only [evalWord_cons, evalWord_append] at h
    exact h
  calc evalWord Γ (pre ++ mid ++ suf) * of Γ M v x
    _ = (evalWord Γ pre * (evalWord Γ (mid.eraseIdx idx.1) *
          of Γ M (mid[idx]).1 (mid[idx]).2.1) * evalWord Γ suf) * of Γ M v x := by
        simp only [evalWord_append, hsh_mid.evalWord_eq, evalWord_singleton]
    _ = (evalWord Γ pre * evalWord Γ (mid.eraseIdx idx.1) *
          (of Γ M (mid[idx]).1 (mid[idx]).2.1 * evalWord Γ suf)) * of Γ M v x := by
        simp only [mul_assoc]
    _ = (evalWord Γ pre * evalWord Γ (mid.eraseIdx idx.1) *
          (evalWord Γ suf * of Γ M (mid[idx]).1 (mid[idx]).2.1)) * of Γ M v x := by
        rw [hcomm]
    _ = evalWord Γ (pre ++ mid.eraseIdx idx.1 ++ suf) *
          (of Γ M v (hv ▸ (mid[idx]).2.1) * of Γ M v x) := by
        simp only [evalWord_append, of_getElem_eq' (Γ := Γ) idx hv, mul_assoc]
    _ = evalWord Γ (pre ++ mid.eraseIdx idx.1 ++ suf) * of Γ M v ((hv ▸ (mid[idx]).2.1) * x) := by
        rw [← map_mul]

end MonoidHelpers

section Helpers2

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, One (M v)]

private lemma exists_block_getElem_of_flatten_getElem {L : List (List (Syllable M))}
    (p : Fin L.flatten.length) :
    ∃ (i : Fin L.length) (idx : Fin L[i].length),
      L.flatten[p] = L[i][idx] ∧
      (∀ a ∈ (L.drop (i.1 + 1)).flatten,
        ∃ r : Fin L.flatten.length, p < r ∧ L.flatten[r] = a) ∧
      (∀ (m : ℕ) (_hm : i.1 < m) (hmlt : m < L.length), ∀ a ∈ L[m],
        ∃ r : Fin L.flatten.length, p < r ∧ L.flatten[r] = a) := by
  induction L with
  | nil => exact Fin.elim0 p
  | cons b rest ih =>
    by_cases hp : p.1 < b.length
    · refine ⟨⟨0, by simp⟩, ⟨p.1, hp⟩, by simp [List.getElem_append_left hp], ?_, ?_⟩
      · intro a ha
        simp only [List.drop_succ_cons, List.drop_zero] at ha
        obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp ha
        have hr_lt : b.length + d < (b :: rest).flatten.length := by
          simp only [List.flatten_cons, List.length_append]; omega
        exact ⟨⟨b.length + d, hr_lt⟩, by change p.1 < b.length + d; omega,
          by simp [List.getElem_append_right (Nat.le_add_right b.length d)]⟩
      · intro m hm hmlt a ha
        have hm' : m - 1 < rest.length := by simp at hmlt; omega
        have hget : (b :: rest)[m]'hmlt = rest[m - 1]'hm' := by
          rcases m with _ | d
          · omega
          · simp
        rw [hget] at ha
        have ha_flat : a ∈ rest.flatten :=
          List.mem_flatten.mpr ⟨rest[m - 1]'hm', List.getElem_mem hm', ha⟩
        obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp ha_flat
        have hr_lt : b.length + d < (b :: rest).flatten.length := by
          simp only [List.flatten_cons, List.length_append]; omega
        exact ⟨⟨b.length + d, hr_lt⟩, by change p.1 < b.length + d; omega,
          by simp [List.getElem_append_right (Nat.le_add_right b.length d)]⟩
    · have hp_ge : b.length ≤ p.1 := Nat.not_lt.mp hp
      have hp_lt : p.1 < b.length + rest.flatten.length := by
        have h2 := p.2
        simp only [List.flatten_cons, List.length_append] at h2
        exact h2
      obtain ⟨i', idx', hget', hafter', hm'⟩ := ih ⟨p.1 - b.length, by omega⟩
      refine ⟨i'.succ, idx', by simpa [List.getElem_append_right hp_ge] using hget', ?_, ?_⟩
      · intro a ha; obtain ⟨r', hr', rfl⟩ := hafter' a ha
        have hr'_lt : r'.1 < rest.flatten.length := r'.2
        have hr_lt : b.length + r'.1 < (b :: rest).flatten.length := by
          simp only [List.flatten_cons, List.length_append]; omega
        exact ⟨⟨b.length + r'.1, hr_lt⟩,
          by change p.1 < b.length + r'.1; change p.1 - b.length < r'.1 at hr'; omega,
          by simp [List.getElem_append_right (Nat.le_add_right b.length r'.1)]⟩
      · intro m hm hmlt a ha
        have hm1 : m - 1 < rest.length := by simp at hmlt; omega
        have hget : (b :: rest)[m]'hmlt = rest[m - 1]'hm1 := by
          rcases m with _ | d
          · omega
          · simp
        rw [hget] at ha
        have hlt_m1 : i'.1 < m - 1 := by
          have h1 : i'.1 + 1 < m := hm
          omega
        obtain ⟨r', hr', rfl⟩ := hm' (m - 1) hlt_m1 hm1 a ha
        have hr'_lt : r'.1 < rest.flatten.length := r'.2
        have hr_lt : b.length + r'.1 < (b :: rest).flatten.length := by
          simp only [List.flatten_cons, List.length_append]; omega
        exact ⟨⟨b.length + r'.1, hr_lt⟩,
          by change p.1 < b.length + r'.1; change p.1 - b.length < r'.1 at hr'; omega,
          by simp [List.getElem_append_right (Nat.le_add_right b.length r'.1)]⟩

end Helpers2

section SyllableDeletionAndReplacement

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*}

/-- **Lemma 3.4**: Deleting a syllable whose vertex is adjacent to every later syllable in a
reduced word yields a reduced word. -/
theorem isReducedWord_eraseIdx_of_adj_suffix [∀ v, One (M v)] {W : List (Syllable M)}
    (hW : IsReducedWord Γ W) (k : Fin W.length)
    (hadj : ∀ j : Fin W.length, k < j → Γ.Adj (W[k]).1 (W[j]).1) :
    IsReducedWord Γ (W.eraseIdx k.1) := by
  have hsplit : W = W.take k.1 ++ W[k] :: W.drop (k.1 + 1) := by simp [List.take_append_drop]
  have hadj_drop : ∀ a ∈ W.drop (k.1 + 1), Γ.Adj (W[k]).1 a.1 := fun a ha ↦ by
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ha
    have hr_lt : k.1 + 1 + r < W.length := by simp at hr; omega
    have hget : (W.drop (k.1 + 1))[r]'hr = W[k.1 + 1 + r]'hr_lt := by simp
    rw [hget]; exact hadj ⟨k.1 + 1 + r, hr_lt⟩ (by change k.1 < k.1 + 1 + r; omega)
  have hsh : ShuffleEquiv Γ W (W.eraseIdx k.1 ++ [W[k]]) := by
    conv_lhs => rw [hsplit]
    rw [List.eraseIdx_eq_take_drop_succ, List.append_assoc]
    simpa using (shuffleEquiv_cons_append_of_adj W[k] [] hadj_drop).append_left (W.take k.1)
  exact ((hsh.isReducedWord_iff).mp hW).of_isPrefix ⟨[W[k]], rfl⟩

/-- Dropping the last block of a left Foata normal form preserves `IsLFNF`. -/
theorem isLFNF_dropLast [∀ v, One (M v)] {blocks : List (List (Syllable M))}
    (h : IsLFNF Γ blocks) : IsLFNF Γ blocks.dropLast := by
  induction blocks using List.reverseRecOn with
  | nil => simp
  | append_singleton init last _ =>
    rcases h with ⟨hred, hcb, hne, hadj⟩
    simp only [List.dropLast_concat]
    refine ⟨hred.of_isPrefix ⟨last, by simp⟩, fun b hb ↦ hcb b (List.mem_append_left _ hb),
      fun b hb ↦ hne b (List.mem_append_left _ hb), fun i hi α hα ↦ ?_⟩
    have hi' : i + 1 < (init ++ [last]).length := by simp; omega
    have h1 := hadj i hi' α
    rw [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_of_succ_lt hi)] at h1
    exact h1 hα

/-- **Lemma 3.5 (i)**: Deleting a syllable `t = blocks[j][idx]` from block `j` of a left Foata
normal form whose vertex is adjacent to all vertices in blocks `> j` either empties block `j` (which
can only happen when `j` is the last block, leaving `blocks.dropLast` in LFNF) or yields an LFNF
with the reduced `j`-th block. -/
theorem isLFNF_eraseIdx_block [∀ v, Monoid (M v)] {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (j : Fin blocks.length) (idx : Fin blocks[j].length)
    (hadj : ∀ (m : ℕ) (_hm : j.1 < m) (hmlt : m < blocks.length),
      ∀ β ∈ wordSupport blocks[m], Γ.Adj (blocks[j][idx]).1 β) :
    (blocks[j].eraseIdx idx.1 = [] → j.1 + 1 = blocks.length ∧ IsLFNF Γ blocks.dropLast) ∧
      (blocks[j].eraseIdx idx.1 ≠ [] → IsLFNF Γ (blocks.set j.1 (blocks[j].eraseIdx idx.1))) := by
  set t := blocks[j][idx]; set bj' := blocks[j].eraseIdx idx.1
  have hbj_cb : IsCompleteBlock Γ blocks[j] := hblocks.2.1 blocks[j] (List.getElem_mem j.2)
  refine ⟨fun hemp ↦ ?_, fun hne ↦ ?_⟩
  · refine ⟨?_, isLFNF_dropLast hblocks⟩
    by_contra hnotlast
    have hj_succ_lt : j.1 + 1 < blocks.length := by omega
    have hidx_lt : idx.1 < blocks[j].length := idx.2
    have hbj_len : blocks[j].length = 1 := by
      have h1 : bj'.length = blocks[j].length - 1 := List.length_eraseIdx_of_lt idx.2
      have h2 : bj'.length = 0 := by simp [hemp]
      omega
    have hbj_eq : blocks[j] = [t] := by
      rcases h : blocks[j] with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp [h] at hbj_len
      · have hidx0 : idx.1 = 0 := by omega
        have ha : a = t := by
          have hget : blocks[j][idx] = a := by simp [h, hidx0]
          exact hget.symm
        subst ha; rfl
      · simp [h] at hbj_len
    let w_next := blocks[j.1 + 1]
    have htw_cb : IsCompleteBlock Γ (t :: w_next) :=
      isCompleteBlock_cons_iff''.mpr
        ⟨hblocks.2.1 w_next (List.getElem_mem hj_succ_lt), hadj (j.1 + 1) (by omega) hj_succ_lt⟩
    have hsplit_b : blocks = blocks.take j.1 ++ blocks[j] :: blocks.drop (j.1 + 1) := by
      simp [List.take_append_drop]
    have hdrop_split : blocks.drop (j.1 + 1) = w_next :: blocks.drop (j.1 + 2) :=
      List.drop_eq_getElem_cons hj_succ_lt
    let blocks' := blocks.take j.1 ++ (t :: w_next) :: blocks.drop (j.1 + 2)
    have hflat' : blocks'.flatten = blocks.flatten := by
      calc blocks'.flatten
        _ = (blocks.take j.1).flatten ++ (t :: w_next) ++ (blocks.drop (j.1 + 2)).flatten := by
            simp [blocks', List.append_assoc]
        _ = (blocks.take j.1).flatten ++ blocks[j] ++
              (w_next :: blocks.drop (j.1 + 2)).flatten := by
            simp [hbj_eq, List.append_assoc]
        _ = (blocks.take j.1 ++ blocks[j] :: blocks.drop (j.1 + 1)).flatten := by
            rw [← hdrop_split]
            simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
        _ = blocks.flatten := by rw [← hsplit_b]
    have hcomp' : ∀ c ∈ blocks', IsCompleteBlock Γ c := fun c hc ↦
      (List.mem_append.mp hc).elim (fun h ↦ hblocks.2.1 c (List.mem_of_mem_take h))
        (fun h ↦ (List.mem_cons.mp h).elim (fun h' ↦ h' ▸ htw_cb)
          (fun h' ↦ hblocks.2.1 c (List.mem_of_mem_drop h')))
    have hlen_lt' : blocks'.length < blocks.length := by
      have : blocks.length =
          (blocks.take j.1 ++ blocks[j] :: w_next :: blocks.drop (j.1 + 2)).length := by
        rw [← hdrop_split, ← hsplit_b]
      simp only [blocks', List.length_append, List.length_cons, List.length_take,
        Nat.min_eq_left j.2.le] at this ⊢; omega
    have hle := leftBlockLength_le_of_completeBlocks (hflat' ▸ hblocks.1) hcomp'
    rw [hflat', leftBlockLength_evalWord_of_isLFNF hblocks] at hle; omega
  · let blocks' := blocks.set j.1 bj'
    have hsplit_b : blocks = blocks.take j.1 ++ blocks[j] :: blocks.drop (j.1 + 1) := by
      simp [List.take_append_drop]
    have hsplit_b' : blocks' = blocks.take j.1 ++ bj' :: blocks.drop (j.1 + 1) := by
      simp [blocks', List.set_eq_take_append_cons_drop, j.2]
    have hbj_split : blocks[j] = blocks[j].take idx.1 ++ t :: blocks[j].drop (idx.1 + 1) := by
      simp [t, List.take_append_drop]
    have hbj'_eq : bj' = blocks[j].take idx.1 ++ blocks[j].drop (idx.1 + 1) :=
      List.eraseIdx_eq_take_drop_succ blocks[j] idx.1
    let pre_all := (blocks.take j.1).flatten ++ blocks[j].take idx.1
    let suf_all := blocks[j].drop (idx.1 + 1) ++ (blocks.drop (j.1 + 1)).flatten
    have hflat_orig : blocks.flatten = pre_all ++ t :: suf_all := by
      conv_lhs => rw [hsplit_b, hbj_split]
      simp only [List.flatten_append, List.flatten_cons, List.cons_append, List.append_assoc,
        pre_all, suf_all, t]
    have hflat_new : blocks'.flatten = pre_all ++ suf_all := by
      rw [hsplit_b', hbj'_eq]; simp [pre_all, suf_all, List.append_assoc]
    let k : Fin blocks.flatten.length := ⟨pre_all.length, by rw [hflat_orig]; simp⟩
    have hk_get : blocks.flatten[k] = t := by
      have : (pre_all ++ t :: suf_all)[pre_all.length]'(by simp) = t := by simp
      simp [k, hflat_orig]
    have herase_flat : blocks.flatten.eraseIdx k.1 = blocks'.flatten := by
      have hk_val : k.1 = pre_all.length := rfl
      rw [hk_val, hflat_orig, hflat_new]
      simp [List.eraseIdx_append_of_length_le (Nat.le_refl pre_all.length)]
    have hlen_pa : pre_all.length + 1 + suf_all.length = blocks.flatten.length := by
      rw [hflat_orig]; simp; omega
    have hadj_k : ∀ r : Fin blocks.flatten.length, k < r →
        Γ.Adj (blocks.flatten[k]).1 (blocks.flatten[r]).1 := by
      intro r hr; rw [hk_get]
      have hr_gt : pre_all.length < r.1 := hr
      have hr_lt_tot : r.1 < (pre_all ++ t :: suf_all).length := hflat_orig ▸ r.2
      have hr_get : blocks.flatten[r] = suf_all[r.1 - (pre_all.length + 1)]'(by omega) := by
        have h1 : (pre_all ++ t :: suf_all)[r.1]'hr_lt_tot =
            (t :: suf_all)[r.1 - pre_all.length]'(by simp; omega) :=
          List.getElem_append_right (Nat.le_of_lt hr_gt)
        have hdiff : r.1 - pre_all.length = (r.1 - (pre_all.length + 1)) + 1 := by omega
        have h2 : (t :: suf_all)[r.1 - pre_all.length]'(by simp; omega) =
            suf_all[r.1 - (pre_all.length + 1)]'(by omega) := by simp [hdiff]
        simpa [hflat_orig, h2] using h1
      have hmem_suf : blocks.flatten[r] ∈ suf_all := by rw [hr_get]; exact List.getElem_mem _
      rcases List.mem_append.mp hmem_suf with hmem_drop_bj | hmem_drop_blocks
      · have hne_v : (blocks.flatten[r]).1 ≠ t.1 := fun heq ↦ by
          have hnd := hbj_cb.nodup_fst
          rw [hbj_split, List.map_append, List.map_cons, List.nodup_append] at hnd
          exact (List.nodup_cons.mp hnd.2.1).1 (heq ▸ List.mem_map_of_mem hmem_drop_bj)
        exact hbj_cb.pairwise_adj (mem_wordSupport_iff.mpr ⟨t, List.getElem_mem idx.2, rfl⟩)
          (mem_wordSupport_iff.mpr ⟨blocks.flatten[r], List.mem_of_mem_drop hmem_drop_bj, rfl⟩)
          hne_v.symm
      · obtain ⟨b_m, hb_m_mem, hmem_bm⟩ := List.mem_flatten.mp hmem_drop_blocks
        obtain ⟨d, hd_lt, rfl⟩ := List.mem_iff_getElem.mp hb_m_mem
        have hd_lt' : d < (blocks.drop (j.1 + 1)).length := hd_lt
        simp only [List.length_drop] at hd_lt'
        have hget_bm : (blocks.drop (j.1 + 1))[d]'hd_lt = blocks[j.1 + 1 + d] := by simp
        rw [hget_bm] at hmem_bm
        exact hadj (j.1 + 1 + d) (by omega) (by omega) (blocks.flatten[r]).1
          (mem_wordSupport_iff.mpr ⟨blocks.flatten[r], hmem_bm, rfl⟩)
    refine ⟨by rw [← herase_flat]; exact isReducedWord_eraseIdx_of_adj_suffix hblocks.1 k hadj_k,
      fun c hc ↦ (List.mem_or_eq_of_mem_set hc).elim (hblocks.2.1 c)
        (fun h ↦ h ▸ hbj_cb.of_sublist (List.eraseIdx_sublist blocks[j] idx.1)),
      fun c hc ↦ (List.mem_or_eq_of_mem_set hc).elim (hblocks.2.2.1 c) (fun h ↦ h ▸ hne),
      fun i hi α hα ↦ ?_⟩
    have hlen' : blocks'.length = blocks.length := by simp [blocks']
    have hi' : i + 1 < blocks.length := hlen' ▸ hi
    by_cases hij : i = j.1
    · have hget_next : blocks'[i + 1]'hi = blocks[i + 1] := by
        simp only [blocks', List.getElem_set_of_ne (by omega : j.1 ≠ i + 1)]
      have hget_cur : blocks'[i]'(Nat.lt_of_succ_lt hi) = bj' := by simp [blocks', hij]
      rw [hget_next] at hα; rw [hget_cur]
      obtain ⟨β, hβ, hnotadj⟩ := hblocks.2.2.2 i hi' α hα
      have hβ_ne : β ≠ t.1 := fun heq ↦
        hnotadj (heq ▸ (hadj (i + 1) (by omega) hi' α hα).symm)
      rcases mem_wordSupport_iff.mp hβ with ⟨s, hs, rfl⟩
      have hget_bi : blocks[i]'(Nat.lt_of_succ_lt hi') = blocks[j] := by congr 1
      have hs_bj' : s ∈ bj' := by
        rw [hget_bi, hbj_split] at hs; rw [hbj'_eq]
        rcases List.mem_append.mp hs with hs | hs
        · exact List.mem_append_left _ hs
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact (hβ_ne rfl).elim
          · exact List.mem_append_right _ hs
      exact ⟨s.1, mem_wordSupport_iff.mpr ⟨s, hs_bj', rfl⟩, hnotadj⟩
    · have hget_cur : blocks'[i]'(Nat.lt_of_succ_lt hi) = blocks[i] := by
        simp only [blocks', List.getElem_set_of_ne (Ne.symm hij)]
      rw [hget_cur]
      refine hblocks.2.2.2 i hi' α ?_
      by_cases hi1 : i + 1 = j.1
      · have hget_next : blocks'[i + 1]'hi = bj' := by simp [blocks', hi1]
        rw [hget_next] at hα
        rcases mem_wordSupport_iff.mp hα with ⟨s, hs, rfl⟩
        have hs_orig : s ∈ blocks[i + 1] := by
          have := (List.eraseIdx_sublist blocks[j] idx.1).mem hs
          have hget : blocks[j.1]'j.2 = blocks[i + 1]'hi' := by congr 1; exact hi1.symm
          rwa [← hget]
        exact mem_wordSupport_iff.mpr ⟨s, hs_orig, rfl⟩
      · have hget_next : blocks'[i + 1]'hi = blocks[i + 1] := by
          simp only [blocks', List.getElem_set_of_ne (Ne.symm hi1)]
        rwa [hget_next] at hα

/-- **Lemma 3.5 (ii)**: Replacing any syllable in a block of a left Foata normal form by another
syllable over the same vertex preserves `IsLFNF`. -/
theorem isLFNF_replace_block [∀ v, One (M v)] {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (j : Fin blocks.length) (idx : Fin blocks[j].length)
    (z : Syllable M) (hz : z.1 = (blocks[j][idx]).1) :
    IsLFNF Γ (blocks.set j.1 (blocks[j].set idx.1 z)) := by
  let bj' := blocks[j].set idx.1 z; let blocks' := blocks.set j.1 bj'
  have hmap_bj : blocks[j].map Sigma.fst = bj'.map Sigma.fst := by
    apply List.ext_getElem (by simp [bj'])
    intro m _ _
    by_cases hmi : m = idx.1
    · subst hmi; simp [bj', hz]
    · simp only [bj', List.getElem_map, List.getElem_set_of_ne (Ne.symm hmi)]
  have hmap_flat : blocks.flatten.map Sigma.fst = blocks'.flatten.map Sigma.fst := by
    have hsplit_b : blocks = blocks.take j.1 ++ blocks[j] :: blocks.drop (j.1 + 1) := by
      simp [List.take_append_drop]
    have hsplit_b' : blocks' = blocks.take j.1 ++ bj' :: blocks.drop (j.1 + 1) := by
      simp [blocks', List.set_eq_take_append_cons_drop, j.2]
    conv_lhs => rw [hsplit_b]
    rw [hsplit_b']
    simp only [List.flatten_append, List.flatten_cons, List.map_append]
    rw [hmap_bj]
  have hsupp_eq : ∀ m (hm : m < blocks.length),
      wordSupport (blocks'[m]'(by simp only [blocks', List.length_set]; exact hm)) =
        wordSupport blocks[m] := by
    intro m hm
    by_cases hmj : m = j.1
    · subst hmj
      have hget : blocks'[j.1]'(by simp only [blocks', List.length_set]; exact hm) = bj' :=
        List.getElem_set_self (by simp)
      rw [hget]; exact (wordSupport_eq_of_map_fst_eq' hmap_bj).symm
    · have hget : blocks'[m]'(by simp only [blocks', List.length_set]; exact hm) = blocks[m] := by
        simp only [blocks', List.getElem_set_of_ne (Ne.symm hmj)]
      rw [hget]
  refine ⟨isReducedWord_of_map_fst_eq hmap_flat hblocks.1,
    fun c hc ↦ (List.mem_or_eq_of_mem_set hc).elim (hblocks.2.1 c)
      (fun h ↦ h ▸ isCompleteBlock_of_map_fst_eq' hmap_bj
        (hblocks.2.1 blocks[j] (List.getElem_mem j.2))),
    fun c hc ↦ (List.mem_or_eq_of_mem_set hc).elim (hblocks.2.2.1 c) fun h hemp ↦ by
      have hlen : bj'.length = blocks[j].length := by simp [bj']
      dsimp only [bj'] at hlen
      rw [h] at hemp; rw [hemp] at hlen
      exact hblocks.2.2.1 blocks[j] (List.getElem_mem j.2)
        (List.eq_nil_of_length_eq_zero hlen.symm),
    fun i hi α hα ↦ ?_⟩
  have hi' : i + 1 < blocks.length := by
    simp only [List.length_set] at hi
    exact hi
  rw [hsupp_eq (i + 1) hi'] at hα; rw [hsupp_eq i (Nat.lt_of_succ_lt hi')]
  exact hblocks.2.2.2 i hi' α hα

end SyllableDeletionAndReplacement

section RightMultiplication

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- Empty-word case of **Lemma 3.6**: multiplying the empty LFNF by a nontrivial vertex syllable
`of Γ M v x` (`x ≠ 1`) produces the single-block LFNF `[[⟨v, ⟨x, hx⟩⟩]]` of block length `1`. -/
theorem blockLength_one_mul_of_ne_one {v : V} {x : M v} (hx : x ≠ 1) :
    IsLFNF Γ ([[⟨v, ⟨x, hx⟩⟩]] : List (List (Syllable M))) ∧
      evalWord Γ ([[⟨v, ⟨x, hx⟩⟩]] : List (List (Syllable M))).flatten =
        evalWord Γ ([] : List (List (Syllable M))).flatten * of Γ M v x ∧
      blockLength Γ (evalWord Γ ([] : List (List (Syllable M))).flatten * of Γ M v x) = 1 := by
  have hsing : IsLFNF Γ ([[⟨v, ⟨x, hx⟩⟩]] : List (List (Syllable M))) :=
    isLFNF_singleton_iff.mpr ⟨isCompleteBlock_singleton Γ _, List.cons_ne_nil _ []⟩
  have heval : evalWord Γ ([[⟨v, ⟨x, hx⟩⟩]] : List (List (Syllable M))).flatten =
      evalWord Γ ([] : List (List (Syllable M))).flatten * of Γ M v x := by simp
  refine ⟨hsing, heval, ?_⟩
  rw [← heval, blockLength_evalWord_of_isLFNF hsing]; rfl

/-- LFNF witness for **Lemma 3.6**: when `v` together with the support of the last block of an
LFNF `blocks` fails to be pairwise adjacent, appending `[⟨v, ⟨x, hx⟩⟩]` produces an LFNF. -/
theorem isLFNF_append_singleton_of_not_pairwise {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (hnonempty : blocks ≠ []) {v : V} {x : M v} (hx : x ≠ 1)
    (hnotadj : ¬ (insert v (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj) :
    IsLFNF Γ (blocks ++ [[⟨v, ⟨x, hx⟩⟩]]) := by
  set last := blocks.getLast hnonempty; set s : Syllable M := ⟨v, ⟨x, hx⟩⟩
  have hlast_cb : IsCompleteBlock Γ last := hblocks.2.1 last (List.getLast_mem hnonempty)
  obtain ⟨β, hβ_mem, hβ_ne, hβ_notadj⟩ :=
    (not_pairwise_insert_iff_of_pairwise hlast_cb.pairwise_adj).mp hnotadj
  have hv_not_last : v ∉ wordSupport last := fun hv ↦
    hβ_notadj (hlast_cb.pairwise_adj hv hβ_mem hβ_ne.symm)
  have hred_ext : IsReducedWord Γ (blocks ++ [[s]]).flatten := by
    have hflat_ext : (blocks ++ [[s]]).flatten = blocks.flatten ++ [s] := by simp
    rw [hflat_ext]; intro i j hij hv_eq
    by_cases hj_old : j.1 < blocks.flatten.length
    · let i' : Fin blocks.flatten.length := ⟨i.1, Nat.lt_trans hij hj_old⟩
      let j' : Fin blocks.flatten.length := ⟨j.1, hj_old⟩
      obtain ⟨k', hik', hkj', hnotadj'⟩ := hblocks.1 i' j' hij
        (by simpa [i', j', List.getElem_append_left i'.2,
          List.getElem_append_left j'.2] using hv_eq)
      have hk_lt : k'.1 < blocks.flatten.length := k'.2
      have hk_lt' : k'.1 < (blocks.flatten ++ [s]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      refine ⟨⟨k'.1, hk_lt'⟩, hik', hkj', ?_⟩
      simpa [i', List.getElem_append_left i'.2, List.getElem_append_left hk_lt] using hnotadj'
    · have hj_lt : j.1 < blocks.flatten.length + 1 := by simpa using j.2
      have hj_eq : j.1 = blocks.flatten.length := by omega
      have hi_old : i.1 < blocks.flatten.length := by omega
      have hi_v : (blocks.flatten[i.1]'hi_old).1 = v := by
        change (blocks.flatten ++ [s])[i.1].1 = (blocks.flatten ++ [s])[j.1].1 at hv_eq
        rw [List.getElem_append_left hi_old] at hv_eq
        have h2 : (blocks.flatten ++ [s])[j.1] = s := by simp [hj_eq]
        rwa [h2] at hv_eq
      have hflat_split : blocks.flatten = blocks.dropLast.flatten ++ last := by
        conv_lhs => rw [(List.dropLast_append_getLast hnonempty).symm]; simp
      have hlen_app : (blocks.dropLast.flatten ++ last).length = blocks.flatten.length := by
        rw [← hflat_split]
      have hsp_len : blocks.dropLast.flatten.length + last.length = blocks.flatten.length := by
        have := congrArg List.length hflat_split
        simp only [List.length_append] at this
        exact this.symm
      have hi_lt' : i.1 < blocks.flatten.length := hi_old
      have hi_lt_drop : i.1 < blocks.dropLast.flatten.length := by
        by_contra hge
        have hge' : blocks.dropLast.flatten.length ≤ i.1 := Nat.not_lt.mp hge
        have hget_last : blocks.flatten[i.1]'hi_old =
            last[i.1 - blocks.dropLast.flatten.length]'(by omega) := by
          simpa [hflat_split] using
            (List.getElem_append_right hge' :
              (blocks.dropLast.flatten ++ last)[i.1]'(by rw [hlen_app]; exact hi_old) =
                last[i.1 - blocks.dropLast.flatten.length]'(by omega))
        apply hv_not_last; rw [← hi_v, hget_last]
        exact mem_wordSupport_iff.mpr ⟨_, List.getElem_mem _, rfl⟩
      obtain ⟨t, ht_last, rfl⟩ := mem_wordSupport_iff.mp hβ_mem
      obtain ⟨idx_t, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ht_last
      let k_pos := blocks.dropLast.flatten.length + idx_t
      have hk_pos_lt : k_pos < blocks.flatten.length := by omega
      have hk_pos_lt' : k_pos < (blocks.flatten ++ [s]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hk_get : (blocks.flatten ++ [s])[k_pos]'hk_pos_lt' = last[idx_t] := by
        rw [List.getElem_append_left hk_pos_lt]
        simp [hflat_split, k_pos]
      refine ⟨⟨k_pos, hk_pos_lt'⟩, by change i.1 < k_pos; omega,
        by change k_pos < j.1; omega, ?_⟩
      change ¬ Γ.Adj (blocks.flatten ++ [s])[i.1].1 (blocks.flatten ++ [s])[k_pos].1
      rw [List.getElem_append_left hi_old, hk_get, hi_v]; exact hβ_notadj
  refine ⟨hred_ext,
    fun b hb ↦ (List.mem_append.mp hb).elim (hblocks.2.1 b)
      (fun h ↦ List.mem_singleton.mp h ▸ isCompleteBlock_singleton Γ s),
    fun b hb ↦ (List.mem_append.mp hb).elim (hblocks.2.2.1 b)
      (fun h ↦ List.mem_singleton.mp h ▸ List.cons_ne_nil s []),
    fun i hi α hα ↦ ?_⟩
  by_cases hip : i + 1 < blocks.length
  · have hget_next : (blocks ++ [[s]])[i + 1]'hi = blocks[i + 1]'hip :=
      List.getElem_append_left hip
    have hget_cur : (blocks ++ [[s]])[i]'(Nat.lt_of_succ_lt hi) =
        blocks[i]'(Nat.lt_of_succ_lt hip) := List.getElem_append_left (Nat.lt_of_succ_lt hip)
    rw [hget_next] at hα; rw [hget_cur]; exact hblocks.2.2.2 i hip α hα
  · have hi_eq : i + 1 = blocks.length := by simp at hi; omega
    have hs_get : (blocks ++ [[s]])[i + 1]'hi = [s] := by simp [hi_eq]
    have hlast_get : (blocks ++ [[s]])[i]'(Nat.lt_of_succ_lt hi) = last := by
      rw [List.getElem_append_left (by omega)]
      simp only [last, List.getLast_eq_getElem]; congr 1; omega
    rw [hs_get, wordSupport_singleton, Finset.mem_singleton] at hα
    subst hα; rw [hlast_get]; exact ⟨β, hβ_mem, hβ_notadj⟩

/-- **Lemma 3.6**: For a non-empty LFNF `blocks` and a nontrivial vertex syllable `of Γ M v x`
(`x ≠ 1`), `blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length + 1` if and
only if `insert v (wordSupport (blocks.getLast hnonempty))` is not pairwise adjacent in `Γ`. -/
theorem blockLength_mul_of_eq_succ_iff {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (hnonempty : blocks ≠ []) {v : V} {x : M v} (hx : x ≠ 1) :
    blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length + 1 ↔
      ¬ (insert v (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj := by
  set last := blocks.getLast hnonempty; set s : Syllable M := ⟨v, ⟨x, hx⟩⟩
  have hpos : 1 ≤ blocks.length := List.length_pos_iff.mpr hnonempty
  refine ⟨fun hlen ↦ ?_, fun hnotadj ↦ ?_⟩
  · by_contra hpw
    have hblocks_split : blocks = blocks.dropLast ++ [last] :=
      (List.dropLast_append_getLast hnonempty).symm
    have hlast_cb : IsCompleteBlock Γ last := hblocks.2.1 last (List.getLast_mem hnonempty)
    have hex_last : ∃ b_last' : List (Syllable M),
        IsCompleteBlock Γ b_last' ∧ evalWord Γ b_last' = evalWord Γ last * of Γ M v x := by
      by_cases hv_mem : v ∈ wordSupport last
      · obtain ⟨t, ht_last, htv⟩ := mem_wordSupport_iff.mp hv_mem
        obtain ⟨idx_n, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ht_last
        let idx : Fin last.length := ⟨idx_n, hidx_lt⟩
        have heval_l :=
          evalWord_split_eraseIdx_mul [] last [] hlast_cb idx (fun _ h ↦ (List.not_mem_nil h).elim)
            htv x
        simp only [List.nil_append, List.append_nil] at heval_l
        let y : M v := htv ▸ (last[idx]).2.1
        by_cases hyx : y * x = 1
        · refine ⟨last.eraseIdx idx.1, hlast_cb.of_sublist (List.eraseIdx_sublist last idx.1), ?_⟩
          rw [heval_l, hyx, map_one, mul_one]
        · let z : Syllable M := ⟨v, ⟨y * x, hyx⟩⟩
          let b_last' := last.set idx.1 z
          have hmap_l : last.map Sigma.fst = b_last'.map Sigma.fst := by
            apply List.ext_getElem (by simp [b_last'])
            intro m _ _
            by_cases hmi : m = idx.1
            · subst hmi
              have hset : b_last'[m]'(by simp [b_last', hidx_lt]) = z := by
                dsimp only [b_last']
                exact List.getElem_set_self (by simp)
              simp only [List.getElem_map]
              exact htv.trans (congrArg Sigma.fst hset.symm)
            · simp only [b_last', List.getElem_map, List.getElem_set_of_ne (Ne.symm hmi)]
          have hb_cb : IsCompleteBlock Γ b_last' := isCompleteBlock_of_map_fst_eq' hmap_l hlast_cb
          let idx' : Fin b_last'.length := ⟨idx.1, by simp [b_last', idx.2]⟩
          have hget' : b_last'[idx'] = z := by simp [b_last', idx']
          have herase' : b_last'.eraseIdx idx'.1 = last.eraseIdx idx.1 := by
            simp [b_last', idx', List.eraseIdx_eq_take_drop_succ, List.take_set_of_le,
              List.drop_set_of_lt]
          have hsh' := shuffleEquiv_eraseIdx_append_getElem_of_isCompleteBlock' hb_cb idx'
          have hsh'_eval := hsh'.evalWord_eq
          rw [hget', herase'] at hsh'_eval
          refine ⟨b_last', hb_cb, ?_⟩
          rw [heval_l, hsh'_eval]
          simp [z, y]
      · refine ⟨last ++ [s], isCompleteBlock_append_singleton_iff'.mpr ⟨hlast_cb, fun β hβ ↦
          (pairwise_insert_iff_of_pairwise hlast_cb.pairwise_adj).mp hpw β hβ
            (fun h ↦ hv_mem (h ▸ hβ))⟩, by simp [s]⟩
    obtain ⟨b_last', hb_last', heval_last'⟩ := hex_last
    let blocks' := blocks.dropLast ++ [b_last']
    have hcomp' : ∀ b ∈ blocks', IsCompleteBlock Γ b := fun b hb ↦
      (List.mem_append.mp hb).elim
        (fun h ↦ hblocks.2.1 b (hblocks_split ▸ List.mem_append_left _ h))
        (fun h ↦ List.mem_singleton.mp h ▸ hb_last')
    have heval' : evalWord Γ blocks'.flatten = evalWord Γ blocks.flatten * of Γ M v x := by
      conv_rhs => rw [hblocks_split]
      simp [blocks', evalWord_append, heval_last', mul_assoc]
    have hle := blockLength_le_of_completeBlocks_evalWord hcomp'
    rw [heval'] at hle
    have hlen_b' : blocks'.length = blocks.length := by
      simp [blocks', Nat.sub_add_cancel hpos]
    omega
  · have hlfnf_ext := isLFNF_append_singleton_of_not_pairwise hblocks hnonempty hx hnotadj
    have heval_ext : evalWord Γ (blocks ++ [[s]]).flatten =
        evalWord Γ blocks.flatten * of Γ M v x := by simp [s]
    rw [← heval_ext, blockLength_evalWord_of_isLFNF hlfnf_ext]; simp

private lemma blockLength_mul_cases_of_pairwise {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (hnonempty : blocks ≠ []) {v : V} {x : M v} (hx : x ≠ 1)
    (hpw : (insert v (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj) :
    (∃ (y : M v) (hy : y ≠ 1),
        blocks.getLast hnonempty = [⟨v, ⟨y, hy⟩⟩] ∧ y * x = 1 ∧
        IsLFNF Γ blocks.dropLast ∧
        evalWord Γ blocks.dropLast.flatten = evalWord Γ blocks.flatten * of Γ M v x ∧
        blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length - 1) ∨
      ((¬ ∃ (y : M v) (hy : y ≠ 1),
          blocks.getLast hnonempty = [⟨v, ⟨y, hy⟩⟩] ∧ y * x = 1) ∧
        blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length ∧
        ∃ (i : Fin blocks.length) (bi' : List (Syllable M)),
          bi' ≠ [] ∧ IsReducedWord Γ bi' ∧
          evalWord Γ bi' = evalWord Γ (blocks[i] ++ [⟨v, ⟨x, hx⟩⟩]) ∧
          IsLFNF Γ (blocks.set i.1 bi') ∧
          evalWord Γ (blocks.set i.1 bi').flatten =
            evalWord Γ blocks.flatten * of Γ M v x) := by
  set last := blocks.getLast hnonempty; set s : Syllable M := ⟨v, ⟨x, hx⟩⟩
  have hpos : 1 ≤ blocks.length := List.length_pos_iff.mpr hnonempty
  have hlast_cb : IsCompleteBlock Γ last := hblocks.2.1 last (List.getLast_mem hnonempty)
  have hblocks_split : blocks = blocks.dropLast ++ [last] :=
    (List.dropLast_append_getLast hnonempty).symm
  have heval_drop_of_last : ∀ {y : M v} {hy : y ≠ 1}, last = [⟨v, ⟨y, hy⟩⟩] → y * x = 1 →
      evalWord Γ blocks.dropLast.flatten = evalWord Γ blocks.flatten * of Γ M v x := by
    intro y hy hlast_eq hyx
    conv_rhs => rw [hblocks_split]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      evalWord_append, hlast_eq, evalWord_singleton, mul_assoc]
    rw [← map_mul, hyx, map_one, mul_one]
  have hnot_pred_of_eq : blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length →
      ¬ ∃ (y : M v) (hy : y ≠ 1), last = [⟨v, ⟨y, hy⟩⟩] ∧ y * x = 1 := by
    rintro heq ⟨y, hy, hlast_eq, hyx⟩
    have hbl_drop := blockLength_evalWord_of_isLFNF (isLFNF_dropLast hblocks)
    rw [heval_drop_of_last hlast_eq hyx, heq, List.length_dropLast] at hbl_drop; omega
  by_cases hred_ws : IsReducedWord Γ (blocks.flatten ++ [s])
  · have hv_not_last : v ∉ wordSupport last := by
      intro hv; obtain ⟨t, ht_last, htv⟩ := mem_wordSupport_iff.mp hv
      obtain ⟨idx_n, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp ht_last
      let idx : Fin last.length := ⟨idx_n, hidx_lt⟩
      have hidx_v : (last[idx]).1 = v := hidx_eq ▸ htv
      have hflat_split : blocks.flatten = blocks.dropLast.flatten ++ last := by
        conv_lhs => rw [hblocks_split]; simp
      have hlen_app : (blocks.dropLast.flatten ++ last).length = blocks.flatten.length := by
        rw [← hflat_split]
      have hsp_len : blocks.dropLast.flatten.length + last.length = blocks.flatten.length := by
        have := congrArg List.length hflat_split
        simp only [List.length_append] at this
        exact this.symm
      let p_pos := blocks.dropLast.flatten.length + idx.1
      have hidx_lt' : idx.1 < last.length := idx.2
      have hp_pos_lt : p_pos < blocks.flatten.length := by
        change blocks.dropLast.flatten.length + idx.1 < blocks.flatten.length; omega
      let p : Fin (blocks.flatten ++ [s]).length :=
        ⟨p_pos, by simp only [List.length_append, List.length_singleton]; omega⟩
      have hp_get : (blocks.flatten ++ [s])[p.1] = last[idx] := by
        rw [List.getElem_append_left hp_pos_lt]
        simp [hflat_split, p_pos]
      obtain ⟨k, hpk, hkq, hnotadj⟩ := hred_ws p ⟨blocks.flatten.length, by simp⟩
        (by change p_pos < blocks.flatten.length; omega)
        (by change (blocks.flatten ++ [s])[p.1].1 = _; rw [hp_get]; simpa using hidx_v)
      have hk_lt_flat : k.1 < blocks.flatten.length := hkq
      have hk_gt_drop : blocks.dropLast.flatten.length ≤ k.1 := by change p_pos < k.1 at hpk; omega
      let idx_k : Fin last.length := ⟨k.1 - blocks.dropLast.flatten.length, by omega⟩
      have hk_get : (blocks.flatten ++ [s])[k.1] = last[idx_k] := by
        rw [List.getElem_append_left hk_lt_flat]
        have h_app : (blocks.dropLast.flatten ++ last)[k.1]'(by rw [hlen_app]; exact hk_lt_flat) =
            last[idx_k] := List.getElem_append_right hk_gt_drop
        simp only [hflat_split] at h_app ⊢
        exact h_app
      have hne_vk : (last[idx]).1 ≠ (last[idx_k]).1 := fun heq ↦ by
        have hfin_eq : (⟨idx.1, by simp⟩ : Fin (last.map Sigma.fst).length) =
            ⟨idx_k.1, by simp⟩ :=
          List.nodup_iff_injective_getElem.mp hlast_cb.nodup_fst (by simpa using heq)
        have hval_eq : idx.1 = k.1 - blocks.dropLast.flatten.length := congrArg Fin.val hfin_eq
        change p_pos < k.1 at hpk; omega
      change ¬ Γ.Adj (blocks.flatten ++ [s])[p.1].1 (blocks.flatten ++ [s])[k.1].1 at hnotadj
      rw [hp_get, hk_get] at hnotadj
      exact hnotadj (hlast_cb.pairwise_adj
        (mem_wordSupport_iff.mpr ⟨last[idx], List.getElem_mem idx.2, rfl⟩)
        (mem_wordSupport_iff.mpr ⟨last[idx_k], List.getElem_mem idx_k.2, rfl⟩) hne_vk)
    have hadj_last : ∀ β ∈ wordSupport last, Γ.Adj v β := fun β hβ ↦
      (pairwise_insert_iff_of_pairwise hlast_cb.pairwise_adj).mp hpw β hβ
        (fun h ↦ hv_not_last (h ▸ hβ))
    classical
    let P : Fin blocks.length → Prop := fun i ↦
      ∀ (m : ℕ) (hm : i.1 ≤ m) (hmlt : m < blocks.length), ∀ β ∈ wordSupport blocks[m], Γ.Adj v β
    let S : Finset (Fin blocks.length) := Finset.univ.filter P
    have hS_ne : S.Nonempty := by
      refine ⟨⟨blocks.length - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro m hm hmlt β hβ
      have hget : blocks[m]'hmlt = last := by
        simp only [last, List.getLast_eq_getElem]; congr 1
        exact Nat.le_antisymm (Nat.le_pred_of_lt hmlt) hm
      rw [hget] at hβ; exact hadj_last β hβ
    let i : Fin blocks.length := S.min' hS_ne
    have hi_P : P i := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    let bi' := blocks[i] ++ [s]; let blocks' := blocks.set i.1 bi'
    have hsplit_b : blocks = blocks.take i.1 ++ blocks[i] :: blocks.drop (i.1 + 1) := by
      simp [List.take_append_drop]
    have hsplit_b' : blocks' = blocks.take i.1 ++ bi' :: blocks.drop (i.1 + 1) := by
      simp [blocks', List.set_eq_take_append_cons_drop, i.2]
    have hadj_after : ∀ a ∈ (blocks.drop (i.1 + 1)).flatten, Γ.Adj s.1 a.1 := fun a ha ↦ by
      obtain ⟨bm, hbm_mem, ha_bm⟩ := List.mem_flatten.mp ha
      obtain ⟨d, hd_lt, rfl⟩ := List.mem_iff_getElem.mp hbm_mem
      have hd_lt' : d < (blocks.drop (i.1 + 1)).length := hd_lt
      simp only [List.length_drop] at hd_lt'
      have hget : (blocks.drop (i.1 + 1))[d]'hd_lt = blocks[i.1 + 1 + d] := by simp
      rw [hget] at ha_bm
      exact hi_P (i.1 + 1 + d) (by omega) (by omega) a.1
        (mem_wordSupport_iff.mpr ⟨a, ha_bm, rfl⟩)
    have hsh_b' : ShuffleEquiv Γ blocks'.flatten (blocks.flatten ++ [s]) := by
      have h1 : blocks'.flatten =
          ((blocks.take i.1).flatten ++ blocks[i]) ++ (s :: (blocks.drop (i.1 + 1)).flatten) := by
        rw [hsplit_b']; simp [bi', List.append_assoc]
      have h2 : blocks.flatten ++ [s] =
          ((blocks.take i.1).flatten ++ blocks[i]) ++ ((blocks.drop (i.1 + 1)).flatten ++ [s]) := by
        conv_lhs => rw [hsplit_b]
        simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
      have hsh1 := shuffleEquiv_cons_append_of_adj s [] hadj_after
      simp only [List.append_nil] at hsh1
      rw [h1, h2]
      simpa [List.append_assoc] using hsh1.append_left ((blocks.take i.1).flatten ++ blocks[i])
    have hlfnf_b' : IsLFNF Γ blocks' := by
      refine ⟨(hsh_b'.isReducedWord_iff).mpr hred_ws,
        fun c hc ↦ (List.mem_or_eq_of_mem_set hc).elim (hblocks.2.1 c)
          (fun h ↦ h ▸ isCompleteBlock_append_singleton_iff'.mpr
            ⟨hblocks.2.1 blocks[i] (List.getElem_mem i.2), hi_P i.1 (Nat.le_refl _) i.2⟩),
        fun c hc ↦ (List.mem_or_eq_of_mem_set hc).elim (hblocks.2.2.1 c) (fun h ↦ by simp [h, bi']),
        fun r hr α hα ↦ ?_⟩
      have hlen' : blocks'.length = blocks.length := by simp [blocks']
      have hr' : r + 1 < blocks.length := hlen' ▸ hr
      by_cases hri : r + 1 = i.1
      · have hget_cur : blocks'[r]'(Nat.lt_of_succ_lt hr) = blocks[r] := by
          simp only [blocks', List.getElem_set_of_ne (by omega : i.1 ≠ r)]
        have hget_next : blocks'[r + 1]'hr = bi' := by simp [blocks', hri]
        rw [hget_cur]; rw [hget_next] at hα
        have hsupp_bi' : wordSupport bi' = insert v (wordSupport blocks[i]) := by
          ext w
          simp only [bi', s, mem_wordSupport_iff, List.mem_append, List.mem_singleton,
            Finset.mem_insert]
          constructor
          · rintro ⟨a, ha | rfl, rfl⟩
            · exact Or.inr ⟨a, ha, rfl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨a, ha, rfl⟩)
            · exact ⟨s, Or.inr rfl, rfl⟩
            · exact ⟨a, Or.inl ha, rfl⟩
        rw [hsupp_bi', Finset.mem_insert] at hα
        rcases hα with hαv | hα
        · subst hαv
          by_contra! hall_r
          have hr_P : P ⟨r, Nat.lt_of_succ_lt hr'⟩ := fun m hm hmlt β hβ ↦
            if hmr : m = r then by subst hmr; exact hall_r β hβ
            else hi_P m (by have : r < m := Nat.lt_of_le_of_ne hm (Ne.symm hmr); omega) hmlt β hβ
          have hle_min := Finset.min'_le S ⟨r, Nat.lt_of_succ_lt hr'⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_P⟩)
          change i.1 ≤ r at hle_min; omega
        · have hget_i : blocks[r + 1]'hr' = blocks[i] := by congr 1
          rw [← hget_i] at hα; exact hblocks.2.2.2 r hr' α hα
      · have hget_next : blocks'[r + 1]'hr = blocks[r + 1] := by
          simp only [blocks', List.getElem_set_of_ne (Ne.symm hri)]
        rw [hget_next] at hα
        obtain ⟨β, hβ, hnotadj⟩ := hblocks.2.2.2 r hr' α hα
        refine ⟨β, ?_, hnotadj⟩
        by_cases hri0 : r = i.1
        · have hget_cur : blocks'[r]'(Nat.lt_of_succ_lt hr) = bi' := by simp [blocks', hri0]
          rw [hget_cur]; rcases mem_wordSupport_iff.mp hβ with ⟨a, ha, rfl⟩
          have hget_i : blocks[r]'(Nat.lt_of_succ_lt hr') = blocks[i] := by congr 1
          rw [hget_i] at ha
          exact mem_wordSupport_iff.mpr ⟨a, List.mem_append_left _ ha, rfl⟩
        · have hget_cur : blocks'[r]'(Nat.lt_of_succ_lt hr) = blocks[r] := by
            simp only [blocks', List.getElem_set_of_ne (Ne.symm hri0)]
          rwa [hget_cur]
    have heval_b' : evalWord Γ blocks'.flatten = evalWord Γ blocks.flatten * of Γ M v x := by
      rw [hsh_b'.evalWord_eq]; simp [s]
    have hbl_b' : blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length := by
      rw [← heval_b', blockLength_evalWord_of_isLFNF hlfnf_b']; simp [blocks']
    right
    refine ⟨hnot_pred_of_eq hbl_b', hbl_b', i, bi', by simp [bi'],
      ((hsh_b'.isReducedWord_iff).mpr hred_ws).of_isInfix
        ⟨(blocks.take i.1).flatten, (blocks.drop (i.1 + 1)).flatten,
          by rw [hsplit_b']; simp [List.append_assoc]⟩,
      rfl, hlfnf_b', heval_b'⟩
  · have hnotred' : ¬ IsReducedWord Γ (blocks.flatten ++ [s]) := hred_ws
    rw [isReducedWord_def] at hnotred'; push Not at hnotred'
    obtain ⟨p, q, hpq, hv_eq, hall_adj⟩ := hnotred'
    have hlen_ws : (blocks.flatten ++ [s]).length = blocks.flatten.length + 1 := by simp
    have hq_eq : q.1 = blocks.flatten.length := by
      by_contra hne
      have hq2 : q.1 < blocks.flatten.length + 1 := hlen_ws ▸ q.2
      have hq_lt : q.1 < blocks.flatten.length := by omega
      let p' : Fin blocks.flatten.length := ⟨p.1, Nat.lt_trans hpq hq_lt⟩
      let q' : Fin blocks.flatten.length := ⟨q.1, hq_lt⟩
      obtain ⟨k', hpk', hkq', hnotadj'⟩ := hblocks.1 p' q' hpq
        (by simpa [p', q', List.getElem_append_left p'.2, List.getElem_append_left q'.2]
          using hv_eq)
      have hk_lt : k'.1 < blocks.flatten.length := k'.2
      have hpk_nat : p.1 < k'.1 := hpk'; have hkq_nat : k'.1 < q.1 := hkq'
      refine hnotadj' ?_
      simpa [p', List.getElem_append_left p'.2, List.getElem_append_left hk_lt] using
        hall_adj ⟨k'.1, by omega⟩ (by change p.1 < k'.1; omega) (by change k'.1 < q.1; omega)
    have hp_lt_flat : p.1 < blocks.flatten.length := by omega
    let p_flat : Fin blocks.flatten.length := ⟨p.1, hp_lt_flat⟩
    have hp_v : (blocks.flatten[p_flat]).1 = v := by
      have h1 : (blocks.flatten ++ [s])[p.1] = blocks.flatten[p_flat] :=
        List.getElem_append_left hp_lt_flat
      have h2 : (blocks.flatten ++ [s])[q.1] = s := by simp [hq_eq]
      change (blocks.flatten ++ [s])[p.1].1 = (blocks.flatten ++ [s])[q.1].1 at hv_eq
      rwa [h1, h2] at hv_eq
    have hadj_after_p : ∀ r : Fin blocks.flatten.length, p_flat < r →
        Γ.Adj v (blocks.flatten[r]).1 := fun r hr ↦ by
      have hr_lt : r.1 < blocks.flatten.length := r.2
      have hr_nat : p.1 < r.1 := hr
      have hadj := hall_adj ⟨r.1, by omega⟩
        (by change p.1 < r.1; omega) (by change r.1 < q.1; omega)
      change Γ.Adj (blocks.flatten ++ [s])[p.1].1 (blocks.flatten ++ [s])[r.1].1 at hadj
      rw [List.getElem_append_left hp_lt_flat, List.getElem_append_left hr_lt] at hadj
      change Γ.Adj (blocks.flatten[p_flat]).1 (blocks.flatten[r]).1 at hadj
      rwa [hp_v] at hadj
    obtain ⟨i, idx, hget_p, hafter_flat, hadj_blocks⟩ :=
      exists_block_getElem_of_flatten_getElem p_flat
    let bi := blocks[i]
    let idx_bi : Fin bi.length := idx
    have hv_i : (bi[idx_bi]).1 = v := by rw [← hget_p, hp_v]
    let y : M v := hv_i ▸ (bi[idx_bi]).2.1
    have hof_i := of_getElem_eq' (Γ := Γ) idx_bi hv_i
    have hadj_m' : ∀ (m : ℕ) (hm : i.1 < m) (hmlt : m < blocks.length),
        ∀ β ∈ wordSupport blocks[m], Γ.Adj (bi[idx_bi]).1 β := fun m hm hmlt β hβ ↦ by
      rcases mem_wordSupport_iff.mp hβ with ⟨a, ha, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hadj_blocks m hm hmlt a ha
      rw [hv_i]; exact hadj_after_p r hr
    have hbi_cb : IsCompleteBlock Γ bi := hblocks.2.1 bi (List.getElem_mem i.2)
    have hsh_bi : ShuffleEquiv Γ bi (bi.eraseIdx idx_bi.1 ++ [bi[idx_bi]]) :=
      shuffleEquiv_eraseIdx_append_getElem_of_isCompleteBlock' hbi_cb idx_bi
    let pre_f := (blocks.take i.1).flatten
    let suf_f := (blocks.drop (i.1 + 1)).flatten
    have heval_split : evalWord Γ blocks.flatten * of Γ M v x =
        evalWord Γ (pre_f ++ bi.eraseIdx idx_bi.1 ++ suf_f) * of Γ M v (y * x) := by
      have hadj_suf : ∀ a ∈ suf_f, Γ.Adj (bi[idx_bi]).1 a.1 := fun a ha ↦ by
        obtain ⟨r, hr, rfl⟩ := hafter_flat a ha
        rw [hv_i]; exact hadj_after_p r hr
      have hsplit_b : blocks = blocks.take i.1 ++ bi :: blocks.drop (i.1 + 1) := by
        simp [bi, List.take_append_drop]
      have hflat_b : blocks.flatten = pre_f ++ bi ++ suf_f := by
        conv_lhs => rw [hsplit_b]
        simp only [pre_f, suf_f, List.flatten_append, List.flatten_cons, List.append_assoc]
      exact (congrArg (fun w ↦ evalWord Γ w * of Γ M v x) hflat_b).trans
        (evalWord_split_eraseIdx_mul pre_f bi suf_f hbi_cb idx_bi hadj_suf hv_i x)
    by_cases hyx : y * x = 1
    · let bi' := bi.eraseIdx idx_bi.1
      by_cases hbi'_nil : bi' = []
      · obtain ⟨hi_last, hlfnf_drop⟩ :=
          (isLFNF_eraseIdx_block hblocks i idx hadj_m').1 hbi'_nil
        have hi_eq : i.1 = blocks.length - 1 := Nat.eq_sub_of_add_eq hi_last
        have hbi_eq_last : bi = last := by
          have h1 := congrArg (fun k : {k : ℕ // k < blocks.length} ↦ blocks[k.1]'k.2)
            (Subtype.ext hi_eq : (⟨i.1, i.2⟩ : {k : ℕ // k < blocks.length}) =
              ⟨blocks.length - 1, by omega⟩)
          dsimp only [last]
          rw [List.getLast_eq_getElem]
          exact h1
        have hbi_sing : bi = [bi[idx_bi]] :=
          eq_singleton_of_eraseIdx_eq_nil bi idx_bi.1 idx_bi.2 hbi'_nil
        obtain ⟨y', hy', hy_eq, hs_eq⟩ := syllable_eq_mk_of_fst_eq (bi[idx_bi]) hv_i
        have hy_eq' : y = y' := hy_eq.symm
        have hy_ne : y ≠ 1 := hy_eq' ▸ hy'
        have hlast_eq : last = [⟨v, ⟨y, hy_ne⟩⟩] := by
          rw [← hbi_eq_last, hbi_sing, hs_eq]
          simp [hy_eq']
        have heval_drop := heval_drop_of_last hlast_eq hyx
        have hbl_drop : blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) =
            blocks.length - 1 := by
          rw [← heval_drop, blockLength_evalWord_of_isLFNF hlfnf_drop, List.length_dropLast]
        left
        exact ⟨y, hy_ne, hlast_eq, hyx, hlfnf_drop, heval_drop, hbl_drop⟩
      · have hlfnf_set := (isLFNF_eraseIdx_block hblocks i idx hadj_m').2 hbi'_nil
        have heval_set : evalWord Γ (blocks.set i.1 bi').flatten =
            evalWord Γ blocks.flatten * of Γ M v x := by
          rw [heval_split, hyx, map_one, mul_one, List.set_eq_take_append_cons_drop]
          simp [bi', bi, idx_bi, pre_f, suf_f, i.2, List.append_assoc]
        have hbl_set : blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length := by
          rw [← heval_set, blockLength_evalWord_of_isLFNF hlfnf_set]; simp
        have hsh_bi_s : ShuffleEquiv Γ (bi ++ [s]) (bi' ++ [bi[idx_bi], s]) := by
          simpa [bi', List.append_assoc] using hsh_bi.append_right [s]
        have heval_bi' : evalWord Γ bi' = evalWord Γ (blocks[i] ++ [s]) := by
          change evalWord Γ bi' = evalWord Γ (bi ++ [s])
          rw [hsh_bi_s.evalWord_eq]
          simp only [evalWord_append, evalWord_cons, evalWord_nil, hof_i, s, mul_one]
          change evalWord Γ bi' = evalWord Γ bi' * (of Γ M v y * of Γ M v x)
          rw [← map_mul, hyx, map_one, mul_one]
        right
        exact ⟨hnot_pred_of_eq hbl_set, hbl_set, i, bi', hbi'_nil,
          (hbi_cb.of_sublist (List.eraseIdx_sublist bi idx_bi.1)).1, heval_bi', hlfnf_set,
          heval_set⟩
    · let z : Syllable M := ⟨v, ⟨y * x, hyx⟩⟩
      let bi' := bi.set idx_bi.1 z
      have hlfnf_set : IsLFNF Γ (blocks.set i.1 bi') :=
        isLFNF_replace_block hblocks i idx z hv_i.symm
      have hbi'_mem : bi' ∈ blocks.set i.1 bi' := by
        have hmem := List.getElem_mem (l := blocks.set i.1 bi') (n := i.1) (by simp [i.2])
        rwa [List.getElem_set_self (by simp)] at hmem
      have hbi'_cb : IsCompleteBlock Γ bi' := hlfnf_set.2.1 bi' hbi'_mem
      have hget_bi' : bi'[idx_bi.1]'(by simp [bi', idx_bi.2]) = z := by
        dsimp only [bi']
        exact List.getElem_set_self (by simp)
      have herase_bi' : bi'.eraseIdx idx_bi.1 = bi.eraseIdx idx_bi.1 := by
        dsimp only [bi']
        simp [List.eraseIdx_eq_take_drop_succ, List.take_set_of_le, List.drop_set_of_lt]
      have hsh_bi' : ShuffleEquiv Γ bi' (bi.eraseIdx idx_bi.1 ++ [z]) := by
        simpa [hget_bi', herase_bi'] using
          shuffleEquiv_eraseIdx_append_getElem_of_isCompleteBlock' hbi'_cb
            ⟨idx_bi.1, by simp [bi', idx_bi.2]⟩
      have hsh_bi_s : ShuffleEquiv Γ (bi ++ [s])
          (bi.eraseIdx idx_bi.1 ++ [bi[idx_bi], s]) := by
        simpa [List.append_assoc] using hsh_bi.append_right [s]
      have heval_bi' : evalWord Γ bi' = evalWord Γ (blocks[i] ++ [s]) := by
        change evalWord Γ bi' = evalWord Γ (bi ++ [s])
        rw [hsh_bi'.evalWord_eq, hsh_bi_s.evalWord_eq]
        simp only [evalWord_append, evalWord_cons, evalWord_nil, hof_i, z, s, map_mul, mul_one]
        rfl
      have hcomm_suf : evalWord Γ suf_f * of Γ M v x = of Γ M v x * evalWord Γ suf_f := by
        have hadj_v_suf : ∀ a ∈ suf_f, Γ.Adj v a.1 := fun a ha ↦ by
          obtain ⟨r, hr, rfl⟩ := hafter_flat a ha
          exact hadj_after_p r hr
        have hsh_s := shuffleEquiv_cons_append_of_adj s [] hadj_v_suf
        simp only [List.append_nil] at hsh_s
        have h := hsh_s.evalWord_eq
        simp only [evalWord_cons, evalWord_append, s] at h
        exact h.symm
      have heval_set : evalWord Γ (blocks.set i.1 bi').flatten =
          evalWord Γ blocks.flatten * of Γ M v x := by
        have hsplit_b : blocks = blocks.take i.1 ++ bi :: blocks.drop (i.1 + 1) := by
          simp [bi, List.take_append_drop]
        have hflat_b : blocks.flatten = pre_f ++ bi ++ suf_f := by
          conv_lhs => rw [hsplit_b]
          simp only [pre_f, suf_f, List.flatten_append, List.flatten_cons, List.append_assoc]
        rw [List.set_eq_take_append_cons_drop]
        simp only [i.2, ↓reduceIte, List.flatten_append, List.flatten_cons, evalWord_append]
        change evalWord Γ pre_f * (evalWord Γ bi' * evalWord Γ suf_f) =
          evalWord Γ blocks.flatten * of Γ M v x
        rw [heval_bi', hflat_b]
        simp only [evalWord_append, evalWord_singleton, s, mul_assoc, hcomm_suf]
        rfl
      have hbl_set : blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length := by
        rw [← heval_set, blockLength_evalWord_of_isLFNF hlfnf_set]; simp
      right
      exact ⟨hnot_pred_of_eq hbl_set, hbl_set, i, bi', hlfnf_set.2.2.1 bi' hbi'_mem,
        hbi'_cb.1, heval_bi', hlfnf_set, heval_set⟩

/-- **Lemma 3.7 (i)**: When `insert v (wordSupport (blocks.getLast hnonempty))` is pairwise
adjacent in `Γ`, `blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length - 1`
if and only if `blocks.getLast hnonempty = [⟨v, ⟨y, hy⟩⟩]` for some `y ≠ 1` with `y * x = 1`. -/
theorem blockLength_mul_of_eq_pred_iff {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (hnonempty : blocks ≠ []) {v : V} {x : M v} (hx : x ≠ 1)
    (hpw : (insert v (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj) :
    blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length - 1 ↔
      ∃ (y : M v) (hy : y ≠ 1), blocks.getLast hnonempty = [⟨v, ⟨y, hy⟩⟩] ∧ y * x = 1 := by
  have hpos : 1 ≤ blocks.length := List.length_pos_iff.mpr hnonempty
  rcases blockLength_mul_cases_of_pairwise hblocks hnonempty hx hpw with
    ⟨y, hy, hlast, hyx, _, _, hbl⟩ | ⟨hnot, hbl, _⟩
  · exact ⟨fun _ ↦ ⟨y, hy, hlast, hyx⟩, fun _ ↦ hbl⟩
  · refine ⟨fun hpred ↦ (hnot ?_).elim, fun hex ↦ (hnot hex).elim⟩; omega

/-- LFNF witness for **Lemma 3.7 (i)**: when `blocks.getLast hnonempty = [⟨v, ⟨y, hy⟩⟩]` with
`y * x = 1`, `blocks.dropLast` is an LFNF evaluating to `evalWord Γ blocks.flatten * of Γ M v x`. -/
theorem isLFNF_dropLast_of_blockLength_mul_of_eq_pred {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (hnonempty : blocks ≠ []) {v : V} {x : M v}
    (y : M v) (hy : y ≠ 1) (hlast : blocks.getLast hnonempty = [⟨v, ⟨y, hy⟩⟩])
    (hyx : y * x = 1) :
    IsLFNF Γ blocks.dropLast ∧
      evalWord Γ blocks.dropLast.flatten = evalWord Γ blocks.flatten * of Γ M v x := by
  refine ⟨isLFNF_dropLast hblocks, ?_⟩
  conv_rhs => rw [(List.dropLast_append_getLast hnonempty).symm]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    evalWord_append, hlast, evalWord_singleton, mul_assoc]
  rw [← map_mul, hyx, map_one, mul_one]

/-- **Lemma 3.7 (ii)**: When `insert v (wordSupport (blocks.getLast hnonempty))` is pairwise
adjacent in `Γ` and the cancellation condition of Lemma 3.7(i) does not hold, the block length is
unchanged (`blocks.length`) and `evalWord Γ blocks.flatten * of Γ M v x` admits an LFNF obtained
by replacing a single block `blocks[i]` by a non-empty reduced form `bi'` of
`blocks[i] ++ [⟨v, ⟨x, hx⟩⟩]`. -/
theorem blockLength_mul_of_eq_self {blocks : List (List (Syllable M))}
    (hblocks : IsLFNF Γ blocks) (hnonempty : blocks ≠ []) {v : V} {x : M v} (hx : x ≠ 1)
    (hpw : (insert v (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj)
    (hnotcancel : ¬ ∃ (y : M v) (hy : y ≠ 1),
      blocks.getLast hnonempty = [⟨v, ⟨y, hy⟩⟩] ∧ y * x = 1) :
    blockLength Γ (evalWord Γ blocks.flatten * of Γ M v x) = blocks.length ∧
      ∃ (i : Fin blocks.length) (bi' : List (Syllable M)),
        bi' ≠ [] ∧ IsReducedWord Γ bi' ∧
        evalWord Γ bi' = evalWord Γ (blocks[i] ++ [⟨v, ⟨x, hx⟩⟩]) ∧
        IsLFNF Γ (blocks.set i.1 bi') ∧
        evalWord Γ (blocks.set i.1 bi').flatten = evalWord Γ blocks.flatten * of Γ M v x := by
  rcases blockLength_mul_cases_of_pairwise hblocks hnonempty hx hpw with
    ⟨y, hy, hlast, hyx, _⟩ | ⟨_, hbl, rest⟩
  · exact (hnotcancel ⟨y, hy, hlast, hyx⟩).elim
  · exact ⟨hbl, rest⟩

/-- Right multiplication by any vertex generator `of Γ M v x` increases block length by at most
`1`. -/
theorem blockLength_mul_of_le_succ (g : MonoidGraphProduct Γ M) (v : V) (x : M v) :
    blockLength Γ (g * of Γ M v x) ≤ blockLength Γ g + 1 := by
  classical
  by_cases hx : x = 1
  · subst hx; simp
  · obtain ⟨blocks, hblocks, rfl⟩ := exists_isLFNF Γ g
    let s : Syllable M := ⟨v, ⟨x, hx⟩⟩
    have hcomp : ∀ b ∈ blocks ++ [[s]], IsCompleteBlock Γ b := fun b hb ↦
      (List.mem_append.mp hb).elim (hblocks.2.1 b)
        (fun h ↦ List.mem_singleton.mp h ▸ isCompleteBlock_singleton Γ s)
    have hle := blockLength_le_of_completeBlocks_evalWord hcomp
    have heval : evalWord Γ (blocks ++ [[s]]).flatten = evalWord Γ blocks.flatten * of Γ M v x := by
      simp [s]
    rw [heval] at hle; rw [blockLength_evalWord_of_isLFNF hblocks]; simpa using hle

/-- **Corollary 3.8**: For any `g : MonoidGraphProduct Γ M`, vertex `v : V`, and non-identity
elements `x, y ∈ M v \ {1}`, right multiplication by `of Γ M v x` does not increase the block
length of `g` if and only if right multiplication by `of Γ M v y` does not increase it. -/
theorem blockLength_mul_of_le_iff_of_ne_one {g : MonoidGraphProduct Γ M} {v : V} {x y : M v}
    (hx : x ≠ 1) (hy : y ≠ 1) :
    blockLength Γ (g * of Γ M v x) ≤ blockLength Γ g ↔
      blockLength Γ (g * of Γ M v y) ≤ blockLength Γ g := by
  obtain ⟨blocks, hblocks, rfl⟩ := exists_isLFNF Γ g
  rcases eq_or_ne blocks [] with rfl | hnonempty
  · simp [blockLength_of_ne_one hx, blockLength_of_ne_one hy]
  · have hstep (z : M v) (hz : z ≠ 1) :
        blockLength Γ (evalWord Γ blocks.flatten * of Γ M v z) ≤
          blockLength Γ (evalWord Γ blocks.flatten) ↔
        (insert v (wordSupport (blocks.getLast hnonempty)) : Set V).Pairwise Γ.Adj := by
      have hle_succ := blockLength_mul_of_le_succ (evalWord Γ blocks.flatten) v z
      rw [blockLength_evalWord_of_isLFNF hblocks] at hle_succ ⊢
      rw [← not_iff_not, ← blockLength_mul_of_eq_succ_iff hblocks hnonempty hz]
      omega
    rw [hstep x hx, hstep y hy]

end RightMultiplication

end Papers.arxiv_2403_13614

end
