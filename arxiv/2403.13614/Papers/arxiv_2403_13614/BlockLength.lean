module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Won Cho, Victoria Gould, Nik Ruškuc,
   Dandan Yang, "Graph products of residually finite monoids are residually finite",
   arXiv:2403.13614, https://arxiv.org/abs/2403.13614, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.07.057. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2403_13614.FoataNormalForm

/-!
# Block Length in Graph Products of Monoids

This module formalizes the minimal complete-block decomposition theorem, equality of left and
right block lengths, and the well-defined block length function `\ell_\Gamma` for graph products of
monoids, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_13614.leftBlockLength_le_of_completeBlocks`,
  `Papers.arxiv_2403_13614.rightBlockLength_le_of_completeBlocks`.
- `Papers.arxiv_2403_13614.leftBlockLength_eq_rightBlockLength`,
  `Papers.arxiv_2403_13614.wordLeftBlockLength_eq_wordRightBlockLength`,
  `Papers.arxiv_2403_13614.leftBlockLength_le_of_completeBlocks_evalWord`,
  `Papers.arxiv_2403_13614.leftBlockLength_eq_sInf_completeBlocks`.
- `Papers.arxiv_2403_13614.blockLength`, `Papers.arxiv_2403_13614.wordBlockLength`,
  `Papers.arxiv_2403_13614.blockLength_def`, `Papers.arxiv_2403_13614.wordBlockLength_def`,
  `Papers.arxiv_2403_13614.blockLength_eq_rightBlockLength`,
  `Papers.arxiv_2403_13614.blockLength_evalWord_of_isLFNF`,
  `Papers.arxiv_2403_13614.blockLength_evalWord_of_isRFNF`,
  `Papers.arxiv_2403_13614.wordBlockLength_eq_blockLength_evalWord`,
  `Papers.arxiv_2403_13614.wordBlockLength_eq_of_evalWord_eq`,
  `Papers.arxiv_2403_13614.blockLength_one`,
  `Papers.arxiv_2403_13614.blockLength_eq_zero_iff`,
  `Papers.arxiv_2403_13614.blockLength_of_ne_one`,
  `Papers.arxiv_2403_13614.blockLength_le_of_completeBlocks_evalWord`,
  `Papers.arxiv_2403_13614.blockLength_eq_sInf_completeBlocks`.

## Source correspondence

- `main.tex`, Section 3 (`Block length`, Proposition 3.1 –
  Definition 3.3):
  - `\label{thm:length_min_no_blcok}`: `leftBlockLength_le_of_completeBlocks`,
    `rightBlockLength_le_of_completeBlocks`.
  - `\label{thm:blocklength}`: `leftBlockLength_eq_rightBlockLength`,
    `leftBlockLength_le_of_completeBlocks_evalWord`, `leftBlockLength_eq_sInf_completeBlocks`.
  - `\label{defn:block}`: `blockLength`, `wordBlockLength`, and basic API lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2403_13614

open SimpleGraph SimpleGraph.MonoidGraphProduct

section Helpers

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, One (M v)]

private lemma isCompleteBlock_cons_iff' {s : Syllable M} {b : List (Syllable M)} :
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

private lemma isCompleteBlock_append_singleton_iff {b : List (Syllable M)} {s : Syllable M} :
    IsCompleteBlock Γ (b ++ [s]) ↔ IsCompleteBlock Γ b ∧ ∀ v ∈ wordSupport b, Γ.Adj s.1 v := by
  have hsupp : wordSupport b.reverse = wordSupport b := by ext v; simp [mem_wordSupport_iff]
  rw [← isCompleteBlock_reverse_iff, List.reverse_append, List.reverse_singleton,
    List.singleton_append, isCompleteBlock_cons_iff', isCompleteBlock_reverse_iff, hsupp]

private lemma wordSupport_eq_of_map_fst_eq {W₁ W₂ : List (Syllable M)}
    (hmap : W₁.map Sigma.fst = W₂.map Sigma.fst) : wordSupport W₁ = wordSupport W₂ := by
  ext v; simp only [mem_wordSupport_iff]
  refine ⟨fun ⟨s, hs, hv⟩ ↦ ?_, fun ⟨s, hs, hv⟩ ↦ ?_⟩
  · obtain ⟨t, ht, htv⟩ := List.mem_map.mp (hmap ▸ List.mem_map_of_mem hs)
    exact ⟨t, ht, htv.trans hv⟩
  · obtain ⟨t, ht, htv⟩ := List.mem_map.mp (hmap.symm ▸ List.mem_map_of_mem hs)
    exact ⟨t, ht, htv.trans hv⟩

private lemma isCompleteBlock_of_map_fst_eq {b₁ b₂ : List (Syllable M)}
    (hmap : b₁.map Sigma.fst = b₂.map Sigma.fst) (hb₁ : IsCompleteBlock Γ b₁) :
    IsCompleteBlock Γ b₂ := by
  rw [isCompleteBlock_iff_clique_and_nodup] at hb₁ ⊢
  exact ⟨wordSupport_eq_of_map_fst_eq hmap ▸ hb₁.1, hmap ▸ hb₁.2⟩

private lemma shuffleEquiv_eraseIdx_append_getElem_of_isCompleteBlock {b : List (Syllable M)}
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

private lemma shuffleEquiv_getElem_cons_eraseIdx_of_isCompleteBlock {b : List (Syllable M)}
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

private lemma isReducedWord_reverse' {W : List (Syllable M)} (hW : IsReducedWord Γ W) :
    IsReducedWord Γ W.reverse := by
  intro a b hab hv
  set n := W.length
  have ha : a.1 < n := by simpa [n] using a.2
  have hb : b.1 < n := by simpa [n] using b.2
  let ia : Fin n := ⟨n - 1 - a.1, by omega⟩
  let ib : Fin n := ⟨n - 1 - b.1, by omega⟩
  have hrev_a : (W.reverse[a]).1 = (W[ia]).1 := by simp [ia, n, List.getElem_reverse]
  have hrev_b : (W.reverse[b]).1 = (W[ib]).1 := by simp [ib, n, List.getElem_reverse]
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW ib ia (by change n - 1 - b.1 < n - 1 - a.1; omega)
    (by rw [← hrev_b, ← hrev_a, hv])
  have hik' : n - 1 - b.1 < k.1 := hik; have hkj' : k.1 < n - 1 - a.1 := hkj
  let ic : Fin W.reverse.length := ⟨n - 1 - k.1, by simp [n]; omega⟩
  refine ⟨ic, by change a.1 < n - 1 - k.1; omega, by change n - 1 - k.1 < b.1; omega, ?_⟩
  have hrev_c : (W.reverse[ic]).1 = (W[k]).1 := by
    have hget : W.reverse[ic] = W[W.length - 1 - ic.1] :=
      List.getElem_reverse (by simp [ic, n]; omega)
    rw [hget]; congr 2; simp only [ic, n]; omega
  rw [hv, hrev_b, hrev_c]; exact hnotadj

private lemma shuffleEquiv_reverse' {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) :
    ShuffleEquiv Γ W₁.reverse W₂.reverse := by
  induction h with
  | rel _ _ hs =>
    rcases hs with ⟨pre, suf, s, t, hadj⟩
    simpa [List.append_assoc] using
      ShuffleEquiv.of_step (.swap suf.reverse pre.reverse t s hadj.symm)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma flatten_reverse_map_reverse' (blocks : List (List (Syllable M))) :
    (blocks.reverse.map List.reverse).flatten = blocks.flatten.reverse := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_nil, List.append_nil, List.flatten_cons, List.reverse_append, ih]

end Helpers

section MonoidHelpers

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

private lemma of_syllable_eq (s : Syllable M) {v : V} (hv : s.1 = v) :
    of Γ M s.1 s.2.1 = of Γ M v (hv ▸ s.2.1) := by
  obtain ⟨vb, yb, _⟩ := s
  dsimp only at hv ⊢
  subst hv
  rfl

private lemma of_getElem_eq {b : List (Syllable M)} (idx : Fin b.length)
    {v : V} (hv : (b[idx]).1 = v) :
    of Γ M (b[idx]).1 (b[idx]).2.1 = of Γ M v (hv ▸ (b[idx]).2.1) :=
  of_syllable_eq (b[idx]) hv

private lemma exists_completeBlock_merge_syllable
    {c : List (Syllable M)} (hc : IsCompleteBlock Γ c) {s : Syllable M} {idx : Fin c.length}
    (htc : (c[idx]).1 = s.1) :
    ∃ c' : List (Syllable M),
      IsCompleteBlock Γ c' ∧ c'.length ≤ c.length ∧ evalWord Γ (s :: c) = evalWord Γ c' := by
  have hsh_c := shuffleEquiv_getElem_cons_eraseIdx_of_isCompleteBlock hc idx
  let x : M s.1 := s.2.1; let y : M s.1 := htc ▸ (c[idx]).2.1
  have hof_c := of_getElem_eq (Γ := Γ) idx htc
  by_cases hxy : x * y = 1
  · refine ⟨c.eraseIdx idx.1, hc.of_sublist (List.eraseIdx_sublist c idx.1),
      by simp [List.length_eraseIdx_of_lt idx.2], ?_⟩
    rw [evalWord_cons, hsh_c.evalWord_eq]
    simp only [evalWord_cons, hof_c, ← mul_assoc]
    rw [← map_mul, hxy, map_one, one_mul]
  · let z : Syllable M := ⟨s.1, ⟨x * y, hxy⟩⟩
    let c' := c.set idx.1 z
    have hmap_c : c.map Sigma.fst = c'.map Sigma.fst := by
      apply List.ext_getElem (by simp [c'])
      intro m _ _
      simp only [List.getElem_map]
      by_cases hmi : m = idx.1
      · subst hmi
        simp only [c', List.getElem_set_self]
        exact htc
      · simp only [c', List.getElem_set_of_ne (Ne.symm hmi)]
    have hc'_cb : IsCompleteBlock Γ c' := isCompleteBlock_of_map_fst_eq hmap_c hc
    have hsh_c' : ShuffleEquiv Γ c' (z :: c.eraseIdx idx.1) := by
      have hget' : c'[idx.1]'(by simp [c', idx.2]) = z := by simp [c']
      have herase' : c'.eraseIdx idx.1 = c.eraseIdx idx.1 := by
        simp [c', List.eraseIdx_eq_take_drop_succ, List.take_set_of_le, List.drop_set_of_lt]
      simpa [hget', herase'] using
        shuffleEquiv_getElem_cons_eraseIdx_of_isCompleteBlock hc'_cb ⟨idx.1, by simp [c', idx.2]⟩
    refine ⟨c', hc'_cb, by simp [c'], ?_⟩
    rw [evalWord_cons, hsh_c.evalWord_eq, hsh_c'.evalWord_eq]
    simp only [evalWord_cons, hof_c, z, map_mul, mul_assoc, x, y]

end MonoidHelpers

section MinimalCompleteBlocks

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- **Proposition 3.1**: If a reduced syllable word is partitioned into `n` complete blocks, then
its left block length is at most `n`. -/
theorem leftBlockLength_le_of_completeBlocks {blocks : List (List (Syllable M))}
    (hred : IsReducedWord Γ blocks.flatten) (hcomp : ∀ b ∈ blocks, IsCompleteBlock Γ b) :
    leftBlockLength Γ (evalWord Γ blocks.flatten) ≤ blocks.length := by
  suffices hmain : ∀ n : ℕ, ∀ blocks : List (List (Syllable M)),
      blocks.length = n → IsReducedWord Γ blocks.flatten →
      (∀ b ∈ blocks, IsCompleteBlock Γ b) →
      leftBlockLength Γ (evalWord Γ blocks.flatten) ≤ n from
    hmain blocks.length blocks rfl hred hcomp
  intro n
  refine Nat.strong_induction_on n fun n ih_n blocks hlen hred hcomp ↦ ?_
  induction blocks using List.reverseRecOn with
  | nil => simp
  | append_singleton init₀ last₀ _ =>
    suffices hinner : ∀ k : ℕ, ∀ init : List (List (Syllable M)), ∀ last : List (Syllable M),
        init.length + 1 = n → last.length = k → IsReducedWord Γ (init ++ [last]).flatten →
        (∀ b ∈ init, IsCompleteBlock Γ b) → IsCompleteBlock Γ last →
        leftBlockLength Γ (evalWord Γ (init ++ [last]).flatten) ≤ n from
      hinner last₀.length init₀ last₀ (by simpa using hlen) rfl hred
        (fun b hb ↦ hcomp b (List.mem_append_left _ hb)) (hcomp last₀ (by simp))
    intro k
    refine Nat.strong_induction_on k fun k ih_k init last hinit_len hlast_len hred hcomp_init
      hcomp_last ↦ ?_
    have hinit_lt : init.length < n := by omega
    rcases eq_or_ne last [] with rfl | hlast_ne
    · have hflat : (init ++ [[]]).flatten = init.flatten := by simp
      rw [hflat] at hred ⊢
      exact (ih_n init.length hinit_lt init rfl hred hcomp_init).trans (Nat.le_of_lt hinit_lt)
    · have hred_init : IsReducedWord Γ init.flatten := hred.of_isPrefix ⟨last, by simp⟩
      obtain ⟨p, hp_lfnf, hp_sh⟩ := exists_isLFNF_of_isReducedWord Γ hred_init
      have hp_le : p.length ≤ init.length := by
        have h1 := ih_n init.length hinit_lt init rfl hred_init hcomp_init
        rwa [← hp_sh.evalWord_eq, leftBlockLength_evalWord_of_isLFNF hp_lfnf] at h1
      by_cases hp_lt : p.length < init.length
      · let blocks' := p ++ [last]
        have hlen' : blocks'.length < n := by
          have : blocks'.length = p.length + 1 := by simp [blocks']
          omega
        have hsh' : ShuffleEquiv Γ blocks'.flatten (init ++ [last]).flatten := by
          simpa [blocks'] using hp_sh.append_right last
        have hcomp' : ∀ b ∈ blocks', IsCompleteBlock Γ b := fun b hb ↦
          (List.mem_append.mp hb).elim (hp_lfnf.2.1 b)
            (fun h ↦ List.mem_singleton.mp h ▸ hcomp_last)
        have hres := ih_n blocks'.length hlen' blocks' rfl
          ((hsh'.isReducedWord_iff).mpr hred) hcomp'
        rw [hsh'.evalWord_eq] at hres
        exact hres.trans (Nat.le_of_lt hlen')
      · have hp_eq : p.length = init.length := Nat.le_antisymm hp_le (Nat.not_lt.mp hp_lt)
        rcases eq_or_ne p [] with rfl | hp_ne
        · have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero hp_eq.symm
          subst hinit_nil
          have h1 : leftBlockLength Γ (evalWord Γ ([] ++ [last]).flatten) = 1 := by
            simpa using leftBlockLength_evalWord_of_isLFNF
              (isLFNF_singleton_iff.mpr ⟨hcomp_last, hlast_ne⟩)
          omega
        · let pm := p.getLast hp_ne; let p_init := p.dropLast
          have hp_decomp : p = p_init ++ [pm] := (List.dropLast_append_getLast hp_ne).symm
          by_cases hex : ∃ x ∈ last, ∀ β ∈ wordSupport pm, Γ.Adj x.1 β
          · obtain ⟨x, hx_mem, hx_adj⟩ := hex
            obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hx_mem
            let last' := pre ++ suf; let pm' := pm ++ [x]; let init' := p_init ++ [pm']
            have hinit'_len : init'.length + 1 = n := by
              have hlen_p : p_init.length + 1 = p.length := by
                simpa using congrArg List.length hp_decomp.symm
              simp only [init', List.length_append, List.length_singleton]
              omega
            have hpm'_cb : IsCompleteBlock Γ pm' :=
              isCompleteBlock_append_singleton_iff.mpr
                ⟨hp_lfnf.2.1 pm (List.getLast_mem hp_ne), hx_adj⟩
            have hcomp_init' : ∀ b ∈ init', IsCompleteBlock Γ b := fun b hb ↦
              (List.mem_append.mp hb).elim
                (fun h ↦ hp_lfnf.2.1 b (hp_decomp ▸ List.mem_append_left _ h))
                (fun h ↦ List.mem_singleton.mp h ▸ hpm'_cb)
            have hadj_pre : ∀ a ∈ pre, Γ.Adj x.1 a.1 := fun a ha ↦ by
              have hne : a.1 ≠ x.1 := fun heq ↦ by
                have hnd := hcomp_last.nodup_fst
                rw [List.map_append, List.map_cons, List.nodup_append] at hnd
                exact hnd.2.2 a.1 (List.mem_map_of_mem ha) x.1 List.mem_cons_self heq
              exact hcomp_last.pairwise_adj (mem_wordSupport_iff.mpr ⟨x, by simp, rfl⟩)
                (mem_wordSupport_iff.mpr ⟨a, List.mem_append_left _ ha, rfl⟩) hne.symm
            have hsh_x : ShuffleEquiv Γ (x :: (pre ++ suf)) (pre ++ x :: suf) :=
              shuffleEquiv_cons_append_of_adj x suf hadj_pre
            have hp_flat : p.flatten = p_init.flatten ++ pm := by conv_lhs => rw [hp_decomp]; simp
            have hsh_step :
                ShuffleEquiv Γ (init' ++ [last']).flatten (init ++ [pre ++ x :: suf]).flatten := by
              have h1 : (init' ++ [last']).flatten = p.flatten ++ (x :: (pre ++ suf)) := by
                simp [init', pm', last', hp_flat, List.append_assoc]
              have h2 : (init ++ [pre ++ x :: suf]).flatten =
                  init.flatten ++ (pre ++ x :: suf) := by simp
              rw [h1, h2]; exact hp_sh.append hsh_x
            have hres := ih_k last'.length (by simp [last', ← hlast_len]) init' last' hinit'_len rfl
              ((hsh_step.isReducedWord_iff).mpr hred) hcomp_init'
              (hcomp_last.of_sublist ((List.sublist_cons_self x suf).append_left pre))
            rwa [hsh_step.evalWord_eq] at hres
          · push Not at hex
            have hsh_ext : ShuffleEquiv Γ (p ++ [last]).flatten (init ++ [last]).flatten := by
              simpa using hp_sh.append_right last
            have hlfnf_ext : IsLFNF Γ (p ++ [last]) := by
              refine ⟨(hsh_ext.isReducedWord_iff).mpr hred,
                fun b hb ↦ (List.mem_append.mp hb).elim (hp_lfnf.2.1 b)
                  (fun h ↦ List.mem_singleton.mp h ▸ hcomp_last),
                fun b hb ↦ (List.mem_append.mp hb).elim (hp_lfnf.2.2.1 b)
                  (fun h ↦ List.mem_singleton.mp h ▸ hlast_ne),
                fun i hi α hα ↦ ?_⟩
              by_cases hip : i + 1 < p.length
              · rw [List.getElem_append_left hip] at hα
                rw [List.getElem_append_left (Nat.lt_of_succ_lt hip)]
                exact hp_lfnf.2.2.2 i hip α hα
              · have hi_len : i + 1 < p.length + 1 := by simpa using hi
                have hi_eq : i + 1 = p.length := by omega
                have hlast_get : (p ++ [last])[i + 1]'hi = last := by simp [hi_eq]
                have hpm_get : (p ++ [last])[i]'(Nat.lt_of_succ_lt hi) = pm := by
                  rw [List.getElem_append_left (by omega)]
                  simp only [pm, List.getLast_eq_getElem]; congr 1; omega
                rw [hlast_get] at hα; rw [hpm_get]
                obtain ⟨x, hx_mem, rfl⟩ := mem_wordSupport_iff.mp hα
                exact hex x hx_mem
            rw [← hsh_ext.evalWord_eq, leftBlockLength_evalWord_of_isLFNF hlfnf_ext]
            simp [hp_eq, ← hinit_len]

private lemma rightBlockLength_evalWord_eq_leftBlockLength_reverse {W : List (Syllable M)}
    (hW : IsReducedWord Γ W) :
    rightBlockLength Γ (evalWord Γ W) = leftBlockLength Γ (evalWord Γ W.reverse) := by
  obtain ⟨r, hr_rfnf, hr_sh⟩ := exists_isRFNF_of_isReducedWord Γ hW
  have hl_lfnf : IsLFNF Γ (r.reverse.map List.reverse) := isRFNF_iff_isLFNF_reverse.mp hr_rfnf
  have hl_sh : ShuffleEquiv Γ (r.reverse.map List.reverse).flatten W.reverse := by
    rw [flatten_reverse_map_reverse']; exact shuffleEquiv_reverse' hr_sh
  rw [← hr_sh.evalWord_eq, rightBlockLength_evalWord_of_isRFNF hr_rfnf,
    ← hl_sh.evalWord_eq, leftBlockLength_evalWord_of_isLFNF hl_lfnf]
  simp

/-- Right dual of **Proposition 3.1**: If a reduced syllable word is partitioned into `n` complete
blocks, then its right block length is at most `n`. -/
theorem rightBlockLength_le_of_completeBlocks {blocks : List (List (Syllable M))}
    (hred : IsReducedWord Γ blocks.flatten) (hcomp : ∀ b ∈ blocks, IsCompleteBlock Γ b) :
    rightBlockLength Γ (evalWord Γ blocks.flatten) ≤ blocks.length := by
  rw [rightBlockLength_evalWord_eq_leftBlockLength_reverse hred, ← flatten_reverse_map_reverse']
  have hred_rev : IsReducedWord Γ (blocks.reverse.map List.reverse).flatten := by
    rw [flatten_reverse_map_reverse']; exact isReducedWord_reverse' hred
  have hcomp_rev : ∀ b ∈ blocks.reverse.map List.reverse, IsCompleteBlock Γ b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
    exact isCompleteBlock_reverse_iff.mpr (hcomp b₀ (List.mem_reverse.mp hb₀))
  simpa using leftBlockLength_le_of_completeBlocks hred_rev hcomp_rev

end MinimalCompleteBlocks

section BlockLengthTheorem

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- **Theorem 3.2 (part 1)**: For every element of `MonoidGraphProduct Γ M`, its left block length
equals its right block length. -/
theorem leftBlockLength_eq_rightBlockLength (g : MonoidGraphProduct Γ M) :
    leftBlockLength Γ g = rightBlockLength Γ g := by
  obtain ⟨l, hl_lfnf, hl_eval⟩ := exists_isLFNF Γ g
  obtain ⟨r, hr_rfnf, hr_eval⟩ := exists_isRFNF Γ g
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← hl_eval, leftBlockLength_evalWord_of_isLFNF hl_lfnf]
    conv_rhs => rw [← hr_eval, rightBlockLength_evalWord_of_isRFNF hr_rfnf]
    have h1 := leftBlockLength_le_of_completeBlocks hr_rfnf.1 hr_rfnf.2.1
    rwa [hr_eval, ← hl_eval, leftBlockLength_evalWord_of_isLFNF hl_lfnf] at h1
  · conv_lhs => rw [← hr_eval, rightBlockLength_evalWord_of_isRFNF hr_rfnf]
    conv_rhs => rw [← hl_eval, leftBlockLength_evalWord_of_isLFNF hl_lfnf]
    have h2 := rightBlockLength_le_of_completeBlocks hl_lfnf.1 hl_lfnf.2.1
    rwa [hl_eval, ← hr_eval, rightBlockLength_evalWord_of_isRFNF hr_rfnf] at h2

/-- Word version of **Theorem 3.2 (part 1)**: `wordLeftBlockLength Γ W = wordRightBlockLength Γ W`
for every syllable word `W`. -/
theorem wordLeftBlockLength_eq_wordRightBlockLength (W : List (Syllable M)) :
    wordLeftBlockLength Γ W = wordRightBlockLength Γ W := by
  simp [leftBlockLength_eq_rightBlockLength]

private lemma exists_completeBlocks_merge_tail {b : List (Syllable M)}
    (hb : IsCompleteBlock Γ b) {s : Syllable M} (hs : s ∈ b)
    {rest : List (List (Syllable M))} (hcomp_rest : ∀ c ∈ rest, IsCompleteBlock Γ c)
    {q : Fin rest.flatten.length} (hq_eq : (rest.flatten[q]).1 = s.1)
    (hq_adj : ∀ r : Fin rest.flatten.length, r < q → Γ.Adj s.1 (rest.flatten[r]).1) :
    ∃ (b' : List (Syllable M)) (rest' : List (List (Syllable M))),
      IsCompleteBlock Γ b' ∧
      ShuffleEquiv Γ b (b' ++ [s]) ∧
      (∀ c ∈ rest', IsCompleteBlock Γ c) ∧
      rest'.length = rest.length ∧
      b'.length + rest'.flatten.length < b.length + rest.flatten.length ∧
      evalWord Γ rest'.flatten = evalWord Γ (s :: rest.flatten) := by
  induction rest with
  | nil => exact Fin.elim0 q
  | cons c rest₂ ih =>
    have hc : IsCompleteBlock Γ c := hcomp_rest c List.mem_cons_self
    have hcomp_rest₂ : ∀ d ∈ rest₂, IsCompleteBlock Γ d :=
      fun d hd ↦ hcomp_rest d (List.mem_cons_of_mem c hd)
    by_cases hqc : q.1 < c.length
    · obtain ⟨idx_n, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hs
      let idx_b : Fin b.length := ⟨idx_n, hidx_lt⟩
      let idx_c : Fin c.length := ⟨q.1, hqc⟩
      have htc_fst : (c[idx_c]).1 = (b[idx_b]).1 := by
        have hget : (c ++ rest₂.flatten)[q.1]'(by simp only [List.length_append]; omega) =
            c[idx_c] := List.getElem_append_left hqc
        simpa [← hget] using hq_eq
      let b' := b.eraseIdx idx_b.1
      have hb'_len : b'.length + 1 = b.length := by
        simp only [b', List.length_eraseIdx_of_lt idx_b.2]; omega
      obtain ⟨c', hc'_cb, hc'_le, heval_sc⟩ :=
        exists_completeBlock_merge_syllable (hc := hc) (idx := idx_c) htc_fst
      refine ⟨b', c' :: rest₂, hb.of_sublist (List.eraseIdx_sublist b idx_b.1),
        shuffleEquiv_eraseIdx_append_getElem_of_isCompleteBlock hb idx_b,
        fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hc'_cb) (hcomp_rest₂ d),
        by simp, by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
      simp only [List.flatten_cons, evalWord_append, evalWord_cons, idx_b,
        Fin.getElem_fin] at heval_sc ⊢
      rw [← mul_assoc, ← heval_sc]
    · have hq_ge : c.length ≤ q.1 := Nat.not_lt.mp hqc
      have hq_lt : q.1 < (c ++ rest₂.flatten).length := by simpa using q.2
      have hq_lt' : q.1 < c.length + rest₂.flatten.length := by
        simpa only [List.length_append] using hq_lt
      let q' : Fin rest₂.flatten.length := ⟨q.1 - c.length, by omega⟩
      have hq'_eq : (rest₂.flatten[q']).1 = s.1 := by
        have hget : (c ++ rest₂.flatten)[q.1]'hq_lt = rest₂.flatten[q'] :=
          List.getElem_append_right hq_ge
        simpa [← hget] using hq_eq
      have hq'_adj : ∀ r : Fin rest₂.flatten.length, r < q' → Γ.Adj s.1 (rest₂.flatten[r]).1 := by
        intro r hr
        have hidx_r : c.length + r.1 < (c ++ rest₂.flatten).length := by
          simp only [List.length_append]; omega
        have hget : (c ++ rest₂.flatten)[c.length + r.1]'hidx_r = rest₂.flatten[r] := by
          rw [List.getElem_append_right (Nat.le_add_right c.length r.1)]
          simp [Nat.add_sub_cancel_left]
        have hlt_q : c.length + r.1 < q.1 := by
          have hr_lt : r.1 < q.1 - c.length := hr
          omega
        have h1 := hq_adj ⟨c.length + r.1, by simpa using hidx_r⟩ hlt_q
        change Γ.Adj s.1 (c ++ rest₂.flatten)[c.length + r.1].1 at h1
        rwa [hget] at h1
      obtain ⟨b', rest₂', hb'_cb, hsh_b, hcomp_rest₂', hlen_rest₂', hlt_len, heval_rest₂'⟩ :=
        ih hcomp_rest₂ hq'_eq hq'_adj
      have hadj_c : ∀ u ∈ c, Γ.Adj s.1 u.1 := fun u hu ↦ by
        obtain ⟨idx_u, hidx_u, rfl⟩ := List.mem_iff_getElem.mp hu
        have hidx_u' : idx_u < (c ++ rest₂.flatten).length := by
          simp only [List.length_append]; omega
        have hget : (c ++ rest₂.flatten)[idx_u]'hidx_u' = c[idx_u] :=
          List.getElem_append_left hidx_u
        simpa [← hget] using hq_adj ⟨idx_u, by simpa using hidx_u'⟩ (by change idx_u < q.1; omega)
      have hsh_sc : ShuffleEquiv Γ (s :: c) (c ++ [s]) := by
        simpa using shuffleEquiv_cons_append_of_adj s [] hadj_c
      refine ⟨b', c :: rest₂', hb'_cb, hsh_b,
        fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hc) (hcomp_rest₂' d),
        by simp [hlen_rest₂'], by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
      calc
        evalWord Γ (c :: rest₂').flatten = evalWord Γ c * evalWord Γ rest₂'.flatten := by simp
        _ = evalWord Γ c * (of Γ M s.1 s.2.1 * evalWord Γ rest₂.flatten) := by
          rw [heval_rest₂', evalWord_cons]
        _ = (evalWord Γ c * of Γ M s.1 s.2.1) * evalWord Γ rest₂.flatten := by rw [mul_assoc]
        _ = (of Γ M s.1 s.2.1 * evalWord Γ c) * evalWord Γ rest₂.flatten := by
          have hcomm := hsh_sc.evalWord_eq
          simp only [evalWord_cons, evalWord_append, evalWord_nil, mul_one] at hcomm
          rw [hcomm]
        _ = evalWord Γ (s :: (c :: rest₂).flatten) := by simp [mul_assoc]

private lemma exists_completeBlocks_step_of_not_isReducedWord {blocks : List (List (Syllable M))}
    (hcomp : ∀ b ∈ blocks, IsCompleteBlock Γ b) (hnotred : ¬ IsReducedWord Γ blocks.flatten) :
    ∃ blocks' : List (List (Syllable M)),
      blocks'.length = blocks.length ∧
      (∀ b ∈ blocks', IsCompleteBlock Γ b) ∧
      blocks'.flatten.length < blocks.flatten.length ∧
      evalWord Γ blocks'.flatten = evalWord Γ blocks.flatten := by
  induction blocks with
  | nil => exact (hnotred (isReducedWord_nil Γ)).elim
  | cons b rest ih =>
    have hb : IsCompleteBlock Γ b := hcomp b List.mem_cons_self
    have hcomp_rest : ∀ c ∈ rest, IsCompleteBlock Γ c :=
      fun c hc ↦ hcomp c (List.mem_cons_of_mem b hc)
    by_cases hred_rest : IsReducedWord Γ rest.flatten
    · have hnotred' : ¬ IsReducedWord Γ (b ++ rest.flatten) := by simpa using hnotred
      rw [isReducedWord_def] at hnotred'; push Not at hnotred'
      obtain ⟨p, q, hpq, hv_eq, hall_adj⟩ := hnotred'
      have hq_ge_b : b.length ≤ q.1 := by
        by_contra hlt
        have hq_lt : q.1 < b.length := Nat.lt_of_not_ge hlt
        have hp_lt : p.1 < b.length := Nat.lt_trans hpq hq_lt
        obtain ⟨k', hpk', hkq', hnotadj⟩ := hb.1 ⟨p.1, hp_lt⟩ ⟨q.1, hq_lt⟩ hpq
          (by simpa [List.getElem_append_left hp_lt, List.getElem_append_left hq_lt] using hv_eq)
        have hk_adj := hall_adj ⟨k'.1, by simp; omega⟩ hpk' hkq'
        change Γ.Adj (b ++ rest.flatten)[p.1].1 (b ++ rest.flatten)[k'.1].1 at hk_adj
        rw [List.getElem_append_left hp_lt, List.getElem_append_left k'.2] at hk_adj
        exact hnotadj hk_adj
      have hp_lt_b : p.1 < b.length := by
        by_contra hge
        have hp_ge : b.length ≤ p.1 := Nat.not_lt.mp hge
        have hp_lt_tot : p.1 < b.length + rest.flatten.length := by
          simpa only [List.length_append] using p.2
        have hq_lt_tot : q.1 < b.length + rest.flatten.length := by
          simpa only [List.length_append] using q.2
        let p' : Fin rest.flatten.length := ⟨p.1 - b.length, by omega⟩
        let q' : Fin rest.flatten.length := ⟨q.1 - b.length, by omega⟩
        have hv' : (rest.flatten[p']).1 = (rest.flatten[q']).1 := by
          have hp_get : (b ++ rest.flatten)[p] = rest.flatten[p'] :=
            List.getElem_append_right hp_ge
          have hq_get : (b ++ rest.flatten)[q] = rest.flatten[q'] :=
            List.getElem_append_right hq_ge_b
          simpa [hp_get, hq_get] using hv_eq
        obtain ⟨k', hpk', hkq', hnotadj⟩ := hred_rest p' q'
          (by change p.1 - b.length < q.1 - b.length; omega) hv'
        have hk_lt : k'.1 < rest.flatten.length := k'.2
        have hk_tot : b.length + k'.1 < (b ++ rest.flatten).length := by
          simp only [List.length_append]; omega
        have hpk_tot : p.1 < b.length + k'.1 := by
          have h1 : p.1 - b.length < k'.1 := hpk'
          omega
        have hkq_tot : b.length + k'.1 < q.1 := by
          have h1 : k'.1 < q.1 - b.length := hkq'
          omega
        have hk_adj := hall_adj ⟨b.length + k'.1, hk_tot⟩ hpk_tot hkq_tot
        change Γ.Adj (b ++ rest.flatten)[p.1].1
          (b ++ rest.flatten)[b.length + k'.1].1 at hk_adj
        rw [List.getElem_append_right hp_ge,
          List.getElem_append_right (Nat.le_add_right b.length k'.1)] at hk_adj
        simp only [Nat.add_sub_cancel_left] at hk_adj
        exact hnotadj hk_adj
      let idx_p : Fin b.length := ⟨p.1, hp_lt_b⟩
      have hs_get : (b ++ rest.flatten)[p.1] = b[idx_p] := List.getElem_append_left hp_lt_b
      have hq_lt_tot : q.1 < b.length + rest.flatten.length := by
        simpa only [List.length_append] using q.2
      let q' : Fin rest.flatten.length := ⟨q.1 - b.length, by omega⟩
      have hq'_eq : (rest.flatten[q']).1 = (b[idx_p]).1 := by
        have hq_get : (b ++ rest.flatten)[q.1] = rest.flatten[q'] :=
          List.getElem_append_right hq_ge_b
        have hv_eq' : (b ++ rest.flatten)[p.1].1 = (b ++ rest.flatten)[q.1].1 := hv_eq
        rw [← hq_get, ← hs_get]
        exact hv_eq'.symm
      have hq'_adj : ∀ r : Fin rest.flatten.length, r < q' →
          Γ.Adj (b[idx_p]).1 (rest.flatten[r]).1 := fun r hr ↦ by
        have hr_lt_tot : b.length + r.1 < (b ++ rest.flatten).length := by
          simp only [List.length_append]; omega
        have hr₀_get : (b ++ rest.flatten)[b.length + r.1]'hr_lt_tot = rest.flatten[r] := by
          rw [List.getElem_append_right (Nat.le_add_right b.length r.1)]
          simp [Nat.add_sub_cancel_left]
        have hrq_tot : b.length + r.1 < q.1 := by
          have h1 : r.1 < q.1 - b.length := hr
          omega
        have hadj := hall_adj ⟨b.length + r.1, hr_lt_tot⟩
          (by change p.1 < b.length + r.1; omega) hrq_tot
        change Γ.Adj (b ++ rest.flatten)[p.1].1 (b ++ rest.flatten)[b.length + r.1].1 at hadj
        rwa [hs_get, hr₀_get] at hadj
      obtain ⟨b', rest', hb'_cb, hsh_b, hcomp_rest', hlen_rest', hlt_len, heval_rest'⟩ :=
        exists_completeBlocks_merge_tail hb (List.getElem_mem idx_p.2) hcomp_rest hq'_eq hq'_adj
      refine ⟨b' :: rest', by simp [hlen_rest'],
        fun c hc ↦ (List.mem_cons.mp hc).elim (fun h ↦ h ▸ hb'_cb) (hcomp_rest' c),
        by simp only [List.flatten_cons, List.length_append]; exact hlt_len, ?_⟩
      simp only [List.flatten_cons, evalWord_append]
      rw [heval_rest', hsh_b.evalWord_eq]; simp [mul_assoc]
    · obtain ⟨rest', hlen_rest', hcomp_rest', hlt_rest', heval_rest'⟩ := ih hcomp_rest hred_rest
      refine ⟨b :: rest', by simp [hlen_rest'],
        fun c hc ↦ (List.mem_cons.mp hc).elim (fun h ↦ h ▸ hb) (hcomp_rest' c),
        by simp only [List.flatten_cons, List.length_append]; omega,
        by simp only [List.flatten_cons, evalWord_append, heval_rest']⟩

/-- Any decomposition of a word into complete blocks (even if their concatenation is not reduced)
gives an upper bound on the left block length of its evaluation. -/
theorem leftBlockLength_le_of_completeBlocks_evalWord {blocks : List (List (Syllable M))}
    (hcomp : ∀ b ∈ blocks, IsCompleteBlock Γ b) :
    leftBlockLength Γ (evalWord Γ blocks.flatten) ≤ blocks.length := by
  suffices hmain : ∀ L : ℕ, ∀ blocks : List (List (Syllable M)),
      blocks.flatten.length = L → (∀ b ∈ blocks, IsCompleteBlock Γ b) →
      leftBlockLength Γ (evalWord Γ blocks.flatten) ≤ blocks.length from
    hmain blocks.flatten.length blocks rfl hcomp
  intro L
  refine Nat.strong_induction_on L fun L ih blocks hlen hcomp ↦ ?_
  by_cases hred : IsReducedWord Γ blocks.flatten
  · exact leftBlockLength_le_of_completeBlocks hred hcomp
  · obtain ⟨blocks', hlen_b', hcomp', hlt', heval'⟩ :=
      exists_completeBlocks_step_of_not_isReducedWord hcomp hred
    rw [← heval', ← hlen_b']
    exact ih blocks'.flatten.length (hlen ▸ hlt') blocks' rfl hcomp'

/-- **Theorem 3.2 (part 2)**: The left block length of `g : MonoidGraphProduct Γ M` equals the
minimum number of complete blocks whose product evaluates to `g`. -/
theorem leftBlockLength_eq_sInf_completeBlocks (g : MonoidGraphProduct Γ M) :
    leftBlockLength Γ g =
      sInf {n : ℕ | ∃ blocks : List (List (Syllable M)),
        blocks.length = n ∧ (∀ b ∈ blocks, IsCompleteBlock Γ b) ∧
          evalWord Γ blocks.flatten = g} := by
  let S : Set ℕ := {n : ℕ | ∃ blocks : List (List (Syllable M)),
    blocks.length = n ∧ (∀ b ∈ blocks, IsCompleteBlock Γ b) ∧ evalWord Γ blocks.flatten = g}
  obtain ⟨l, hl_lfnf, hl_eval⟩ := exists_isLFNF Γ g
  have hmem : leftBlockLength Γ g ∈ S := by
    refine ⟨l, ?_, hl_lfnf.2.1, hl_eval⟩
    rw [← hl_eval, leftBlockLength_evalWord_of_isLFNF hl_lfnf]
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  refine le_csInf ⟨leftBlockLength Γ g, hmem⟩ ?_
  rintro n ⟨blocks, rfl, hcomp, rfl⟩
  exact leftBlockLength_le_of_completeBlocks_evalWord hcomp

end BlockLengthTheorem

section BlockLengthDef

variable {V : Type*} (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]

/-- **Definition 3.3**: The block length `\ell_\Gamma(g)` of `g : MonoidGraphProduct Γ M`, defined
as the common value of its left and right block lengths. -/
noncomputable def blockLength (g : MonoidGraphProduct Γ M) : ℕ :=
  leftBlockLength Γ g

/-- **Definition 3.3**: The block length `\ell_\Gamma(W)` of a syllable word `W`, defined as the
block length of any reduced form of `W` (equivalently, `wordLeftBlockLength Γ W`). -/
noncomputable def wordBlockLength (W : List (Syllable M)) : ℕ :=
  wordLeftBlockLength Γ W

/-- Definitional characterization of `blockLength Γ g`. -/
theorem blockLength_def (g : MonoidGraphProduct Γ M) :
    blockLength Γ g = leftBlockLength Γ g := rfl

/-- Definitional characterization of `wordBlockLength Γ W`. -/
theorem wordBlockLength_def (W : List (Syllable M)) :
    wordBlockLength Γ W = wordLeftBlockLength Γ W := rfl

variable {Γ}

/-- `blockLength Γ g` equals `rightBlockLength Γ g`. -/
theorem blockLength_eq_rightBlockLength (g : MonoidGraphProduct Γ M) :
    blockLength Γ g = rightBlockLength Γ g := leftBlockLength_eq_rightBlockLength g

/-- `wordBlockLength Γ W` equals `wordRightBlockLength Γ W`. -/
theorem wordBlockLength_eq_wordRightBlockLength (W : List (Syllable M)) :
    wordBlockLength Γ W = wordRightBlockLength Γ W :=
  wordLeftBlockLength_eq_wordRightBlockLength W

/-- The block length of the evaluation of a left Foata normal form equals its block count. -/
@[simp, grind =] theorem blockLength_evalWord_of_isLFNF {blocks : List (List (Syllable M))}
    (h : IsLFNF Γ blocks) :
    blockLength Γ (evalWord Γ blocks.flatten) = blocks.length :=
  leftBlockLength_evalWord_of_isLFNF h

/-- The block length of the evaluation of a right Foata normal form equals its block count. -/
@[simp, grind =] theorem blockLength_evalWord_of_isRFNF {blocks : List (List (Syllable M))}
    (h : IsRFNF Γ blocks) : blockLength Γ (evalWord Γ blocks.flatten) = blocks.length := by
  rw [blockLength_eq_rightBlockLength, rightBlockLength_evalWord_of_isRFNF h]

/-- Word block length agrees with `blockLength` of the evaluated element. -/
@[simp, grind =] theorem wordBlockLength_eq_blockLength_evalWord (W : List (Syllable M)) :
    wordBlockLength Γ W = blockLength Γ (evalWord Γ W) :=
  wordLeftBlockLength_eq_leftBlockLength_evalWord W

/-- Words evaluating to the same element in `MonoidGraphProduct Γ M` have equal block length. -/
theorem wordBlockLength_eq_of_evalWord_eq {W₁ W₂ : List (Syllable M)}
    (heval : evalWord Γ W₁ = evalWord Γ W₂) :
    wordBlockLength Γ W₁ = wordBlockLength Γ W₂ := wordLeftBlockLength_eq_of_evalWord_eq heval

/-- The identity element `1 : MonoidGraphProduct Γ M` has block length `0`. -/
@[simp, grind =] theorem blockLength_one :
    blockLength Γ (1 : MonoidGraphProduct Γ M) = 0 := leftBlockLength_one

/-- An element of `MonoidGraphProduct Γ M` has block length `0` iff it equals `1`. -/
@[simp, grind =] theorem blockLength_eq_zero_iff {g : MonoidGraphProduct Γ M} :
    blockLength Γ g = 0 ↔ g = 1 := leftBlockLength_eq_zero_iff

/-- Every nontrivial vertex element `of Γ M v x` (`x ≠ 1`) has block length `1`. -/
@[simp, grind =] theorem blockLength_of_ne_one {v : V} {x : M v} (hx : x ≠ 1) :
    blockLength Γ (of Γ M v x) = 1 := leftBlockLength_of_ne_one hx

/-- Any decomposition into complete blocks bounds `blockLength` from above. -/
theorem blockLength_le_of_completeBlocks_evalWord {blocks : List (List (Syllable M))}
    (hcomp : ∀ b ∈ blocks, IsCompleteBlock Γ b) :
    blockLength Γ (evalWord Γ blocks.flatten) ≤ blocks.length :=
  leftBlockLength_le_of_completeBlocks_evalWord hcomp

/-- `blockLength Γ g` equals the minimum number of complete blocks evaluating to `g`. -/
theorem blockLength_eq_sInf_completeBlocks (g : MonoidGraphProduct Γ M) :
    blockLength Γ g =
      sInf {n : ℕ | ∃ blocks : List (List (Syllable M)),
        blocks.length = n ∧ (∀ b ∈ blocks, IsCompleteBlock Γ b) ∧ evalWord Γ blocks.flatten = g} :=
  leftBlockLength_eq_sInf_completeBlocks g

end BlockLengthDef

end Papers.arxiv_2403_13614

end
