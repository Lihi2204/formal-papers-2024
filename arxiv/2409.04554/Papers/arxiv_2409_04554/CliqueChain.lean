module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Locally-Distinct Clique Walk Sequence for Proposition 10(ii)

Constructs an explicit finite sequence `prop10Part2CliqueChain n` on `Fin (2 * n)` (`n ≥ 2`)
starting and ending at `0`, with every window of length `n` pairwise distinct, such that every
`n`-element subset of `Fin (2 * n)` appears as a contiguous `n`-element block strictly before the
final `2 * n` entries, for `arXiv:2409.04554v2` under standard Lean axioms. All declarations
reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `prop10Part2CliqueChain`: explicit locally-distinct clique sequence on `Fin (2 * n)`.
- `prop10Part2CliqueChain_localDistinct`, `prop10Part2CliqueChain_length_ge`,
  `prop10Part2CliqueChain_head`, `prop10Part2CliqueChain_getLast`,
  `prop10Part2CliqueChain_covers`: local distinctness, minimum length, endpoint values `0`, and
  universal `n`-subset window coverage.

## Source correspondence

Supports Section 3 Proposition 10(ii) (`\label{prop_looseness_of_relaxations}`,
`main.tex:960-991`, Figure 4 `\label{fig_proof_of_prop_looseness_of_relaxations_2_general_n}`) of
`main.tex` (`arXiv:2409.04554v2`).
-/

public section

namespace Papers.arxiv_2409_04554

section Prop10Part2Chain

private def LocalDistinct {α : Type*} (n : ℕ) (L : List α) : Prop :=
  ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → j - i < n → L[i]'hi ≠ L[j]'hj

private lemma localDistinct_finRange (n : ℕ) : LocalDistinct n (List.finRange (2 * n)) := by
  intro i j hi hj hij _ heq
  have hnodup : (List.finRange (2 * n)).Nodup := List.nodup_finRange (2 * n)
  exact absurd ((List.Nodup.getElem_inj_iff hnodup).mp heq) hij.ne

private def nextPerm (n : ℕ) (p qS : List (Fin (2 * n))) : List (Fin (2 * n)) :=
  (p.take n).filter (· ∉ qS) ++ (p.drop n).filter (· ∉ qS) ++ qS

private lemma nextPerm_perm (n : ℕ) {p qS : List (Fin (2 * n))}
    (hp : p.Perm (List.finRange (2 * n))) (hqS_nodup : qS.Nodup) :
    (nextPerm n p qS).Perm (List.finRange (2 * n)) := by
  have hnodup_p : p.Nodup := hp.nodup_iff.mpr (List.nodup_finRange (2 * n))
  have hmem_p : ∀ x : Fin (2 * n), x ∈ p := fun x ↦ hp.mem_iff.mpr (List.mem_finRange x)
  have hfilt : ((p.take n).filter (· ∉ qS) ++ (p.drop n).filter (· ∉ qS)) =
      p.filter (· ∉ qS) := by
    rw [← List.filter_append, List.take_append_drop]
  have hq_perm : (p.filter (· ∈ qS)).Perm qS := by
    refine (List.perm_ext_iff_of_nodup (hnodup_p.filter _) hqS_nodup).mpr fun x ↦ ?_
    simp [List.mem_filter, hmem_p x]
  have hsplit : p.Perm (p.filter (· ∉ qS) ++ p.filter (· ∈ qS)) := by
    refine (List.perm_ext_iff_of_nodup hnodup_p ?_).mpr fun x ↦ ?_
    · rw [List.nodup_append]
      exact ⟨hnodup_p.filter _, hnodup_p.filter _, fun a ha1 b hb2 hab ↦ by
        simp only [List.mem_filter, decide_eq_true_eq] at ha1 hb2
        exact absurd (hab ▸ hb2.2) ha1.2⟩
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      by_cases hx : x ∈ qS <;> simp [hx, hmem_p x]
  rw [nextPerm, hfilt]
  exact ((List.Perm.append_left _ hq_perm.symm).trans hsplit.symm).trans hp

private lemma nextPerm_take_drop (n : ℕ) {p qS : List (Fin (2 * n))}
    (hp : p.Perm (List.finRange (2 * n))) (hqS_len : qS.length = n) (hqS_nodup : qS.Nodup) :
    (nextPerm n p qS).take n =
        (p.take n).filter (· ∉ qS) ++ (p.drop n).filter (· ∉ qS) ∧
      (nextPerm n p qS).drop n = qS := by
  have hperm := nextPerm_perm n hp hqS_nodup
  have hlen : (nextPerm n p qS).length = 2 * n := by
    rw [hperm.length_eq, List.length_finRange]
  have hlen1 : ((p.take n).filter (· ∉ qS) ++ (p.drop n).filter (· ∉ qS)).length = n := by
    rw [nextPerm, List.length_append, hqS_len] at hlen; omega
  rw [nextPerm]
  exact ⟨List.take_left' hlen1, List.drop_left' hlen1⟩

private lemma length_filter_add_length_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases ha : p a
    · simp [ha]; omega
    · simp [ha]; omega

private lemma localDistinct_append_nextPerm (n : ℕ) {pref p qS : List (Fin (2 * n))}
    (hdist : LocalDistinct n (pref ++ p)) (hp : p.Perm (List.finRange (2 * n)))
    (hqS_len : qS.length = n) (hqS_nodup : qS.Nodup) :
    LocalDistinct n ((pref ++ p) ++ nextPerm n p qS) := by
  set L := pref ++ p
  set q := nextPerm n p qS
  have hp_len : p.length = 2 * n := by rw [hp.length_eq, List.length_finRange]
  have hp_nodup : p.Nodup := hp.nodup_iff.mpr (List.nodup_finRange (2 * n))
  have hq_perm : q.Perm (List.finRange (2 * n)) := nextPerm_perm n hp hqS_nodup
  have hq_nodup : q.Nodup := hq_perm.nodup_iff.mpr (List.nodup_finRange (2 * n))
  have hq_len : q.length = 2 * n := by rw [hq_perm.length_eq, List.length_finRange]
  obtain ⟨hq_take, _⟩ := nextPerm_take_drop n hp hqS_len hqS_nodup
  have hmem_p : ∀ x : Fin (2 * n), x ∈ p := fun x ↦ hp.mem_iff.mpr (List.mem_finRange x)
  have hU_len : (p.take n).length = n := List.length_take_of_le (by omega)
  have hT_len : (p.drop n).length = n := by rw [List.length_drop, hp_len]; omega
  set U := p.take n
  set T := p.drop n
  set r := (U.filter (· ∉ qS)).length
  have hT_nodup : T.Nodup := hp_nodup.drop
  have hp_in_len : (p.filter (· ∈ qS)).length = n := by
    have hperm_in : (p.filter (· ∈ qS)).Perm qS := by
      refine (List.perm_ext_iff_of_nodup (hp_nodup.filter _) hqS_nodup).mpr fun x ↦ ?_
      simp [List.mem_filter, hmem_p x]
    rw [hperm_in.length_eq, hqS_len]
  have hU_split : (U.filter (· ∉ qS)).length + (U.filter (· ∈ qS)).length = n := by
    have h := length_filter_add_length_filter_not U (fun x ↦ decide (x ∈ qS))
    have hdec : (fun x ↦ decide (x ∉ qS)) = (fun x ↦ !decide (x ∈ qS)) := by
      funext x; simp
    rw [hU_len] at h; rw [hdec, add_comm]; exact h
  have hT_in_len : (T.filter (· ∈ qS)).length = r := by
    have hp_eq : p.filter (· ∈ qS) = U.filter (· ∈ qS) ++ T.filter (· ∈ qS) := by
      rw [← List.filter_append, List.take_append_drop]
    have hlen := (congrArg List.length hp_eq).symm
    rw [hp_in_len, List.length_append] at hlen
    change (U.filter (· ∈ qS)).length + (T.filter (· ∈ qS)).length = n at hlen
    omega
  have hq_take_len : (U.filter (· ∉ qS) ++ T.filter (· ∉ qS)).length = n := by
    have h1 := congrArg List.length hq_take
    rw [List.length_take_of_le (by rw [hq_len]; omega)] at h1
    exact h1.symm
  intro i j hi hj hij hdiff heq
  by_cases hjL : j < L.length
  · have hiL : i < L.length := lt_trans hij hjL
    rw [List.getElem_append_left hiL, List.getElem_append_left hjL] at heq
    exact hdist i j hiL hjL hij hdiff heq
  · by_cases hiL : L.length ≤ i
    · have hiq : i - L.length < q.length := by rw [List.length_append] at hi; omega
      have hjq : j - L.length < q.length := by rw [List.length_append] at hj; omega
      rw [List.getElem_append_right hiL, List.getElem_append_right (le_trans hiL hij.le)] at heq
      have hinj := (List.Nodup.getElem_inj_iff hq_nodup).mp heq
      omega
    · have hiL' : i < L.length := Nat.lt_of_not_le hiL
      have hjL' : L.length ≤ j := Nat.le_of_not_lt hjL
      have hL_len : L.length = pref.length + 2 * n := by rw [List.length_append, hp_len]
      have hm_lt : j - L.length < n := by omega
      let m := j - L.length
      let k := i - (pref.length + n)
      have hk_lt : k < n := by omega
      have hmk : m < k := by omega
      have hipref : pref.length ≤ i := by omega
      have hi_eq : (L ++ q)[i]'hi = T[k]'(by rw [hT_len]; exact hk_lt) := by
        rw [List.getElem_append_left hiL']
        have hi_eq1 : L[i]'hiL' = p[i - pref.length]'(by omega) :=
          List.getElem_append_right hipref
        rw [hi_eq1]
        simp only [T, List.getElem_drop]; congr 1; omega
      have hj_eq : (L ++ q)[j]'hj = (q.take n)[m]'(by
          rw [List.length_take_of_le (by rw [hq_len]; omega)]; exact hm_lt) := by
        rw [List.getElem_append_right hjL', List.getElem_take]
      have hm_flt : m < (U.filter (· ∉ qS) ++ T.filter (· ∉ qS)).length := by
        rw [hq_take_len]; exact hm_lt
      have heq' : T[k]'(by rw [hT_len]; exact hk_lt) =
          (U.filter (· ∉ qS) ++ T.filter (· ∉ qS))[m]'hm_flt := by
        have hm_take : m < (q.take n).length := by
          rw [List.length_take_of_le (by rw [hq_len]; omega)]; exact hm_lt
        have hqt := List.getElem_of_eq hq_take hm_take
        exact hi_eq.symm.trans (heq.trans (hj_eq.trans hqt))
      have hk_lt_T : k < T.length := by rw [hT_len]; exact hk_lt
      have hx_mem_T : T[k]'hk_lt_T ∈ T := List.getElem_mem _
      have hx_notin_U : T[k]'hk_lt_T ∉ U := by
        intro hmem
        have hp_nodup_app : (U ++ T).Nodup := by rwa [List.take_append_drop]
        exact (List.nodup_append.mp hp_nodup_app).2.2 _ hmem _ hx_mem_T rfl
      have hrm : r ≤ m := by
        by_contra hlt
        have hm_lt_r : m < (U.filter (· ∉ qS)).length := Nat.lt_of_not_le hlt
        rw [List.getElem_append_left hm_lt_r] at heq'
        have hx_mem_U : T[k]'hk_lt_T ∈ U := by
          rw [heq']
          exact (List.mem_filter.mp (List.getElem_mem _)).1
        exact hx_notin_U hx_mem_U
      have hm_r_lt : m - r < (T.filter (· ∉ qS)).length := by
        rw [List.length_append] at hq_take_len
        have : r + (T.filter (· ∉ qS)).length = n := hq_take_len
        omega
      have hs_eq : T[k]'hk_lt_T = (T.filter (· ∉ qS))[m - r]'hm_r_lt := by
        rw [heq', List.getElem_append_right hrm]
      have hx_notin_qS : T[k]'hk_lt_T ∉ qS := by
        have hmem := List.mem_filter.mp (hs_eq ▸ List.getElem_mem hm_r_lt)
        simpa using hmem.2
      have hT_split : T = T.take k ++ T[k]'hk_lt_T :: T.drop (k + 1) := by
        have h1 := List.take_append_drop k T
        have h2 : T.drop k = T[k]'hk_lt_T :: T.drop (k + 1) := List.drop_eq_getElem_cons hk_lt_T
        conv_lhs => rw [← h1, h2]
      have hTf_split : T.filter (· ∉ qS) =
          (T.take k).filter (· ∉ qS) ++
            T[k]'hk_lt_T :: (T.drop (k + 1)).filter (· ∉ qS) := by
        conv_lhs => rw [hT_split]
        rw [List.filter_append, List.filter_cons]
        simp [hx_notin_qS]
      have hTf_nodup : (T.filter (· ∉ qS)).Nodup := hT_nodup.filter _
      have hm_r_eq : m - r = ((T.take k).filter (· ∉ qS)).length := by
        let a := ((T.take k).filter (· ∉ qS)).length
        have ha_lt : a < (T.filter (· ∉ qS)).length := by
          rw [hTf_split, List.length_append, List.length_cons]; omega
        have ha_eq : (T.filter (· ∉ qS))[a]'ha_lt = T[k]'hk_lt_T := by
          simp only [a, hTf_split, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_cons_zero]
        exact ((List.Nodup.getElem_inj_iff hTf_nodup).mp (ha_eq.trans hs_eq).symm)
      have hTk_len : (T.take k).length = k :=
        List.length_take_of_le (by rw [hT_len]; exact hk_lt.le)
      have hTk_in : ((T.take k).filter (· ∈ qS)).length ≤ (T.filter (· ∈ qS)).length := by
        have hsub : T.filter (· ∈ qS) =
            (T.take k).filter (· ∈ qS) ++ (T.drop k).filter (· ∈ qS) := by
          rw [← List.filter_append, List.take_append_drop]
        rw [hsub, List.length_append]; omega
      have hTk_sum :
          ((T.take k).filter (· ∉ qS)).length + ((T.take k).filter (· ∈ qS)).length = k := by
        have h := length_filter_add_length_filter_not (T.take k) (fun x ↦ decide (x ∈ qS))
        have hdec : (fun x ↦ decide (x ∉ qS)) = (fun x ↦ !decide (x ∈ qS)) := by
          funext x; simp
        rw [hTk_len] at h; rw [hdec, add_comm]; exact h
      omega

private def chainPerms (n : ℕ) :
    List (Fin (2 * n)) → List (List (Fin (2 * n))) → List (Fin (2 * n))
  | acc, [] => acc
  | acc, qS :: rest =>
    chainPerms n (acc ++ nextPerm n (acc.drop (acc.length - 2 * n)) qS) rest

private lemma chainPerms_append (n : ℕ) (acc : List (Fin (2 * n)))
    (l₁ l₂ : List (List (Fin (2 * n)))) :
    chainPerms n acc (l₁ ++ l₂) = chainPerms n (chainPerms n acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons qS rest ih => exact ih _

private lemma chainPerms_prefix (n : ℕ) (acc : List (Fin (2 * n)))
    (rest : List (List (Fin (2 * n)))) :
    ∃ tail, chainPerms n acc rest = acc ++ tail := by
  induction rest generalizing acc with
  | nil => exact ⟨[], by simp [chainPerms]⟩
  | cons qS rest ih =>
    obtain ⟨t, ht⟩ := ih (acc ++ nextPerm n (acc.drop (acc.length - 2 * n)) qS)
    exact ⟨nextPerm n (acc.drop (acc.length - 2 * n)) qS ++ t, by
      simpa [chainPerms, List.append_assoc] using ht⟩

private lemma chainPerms_spec (n : ℕ) :
    ∀ (rest : List (List (Fin (2 * n)))) (pref p : List (Fin (2 * n))),
      LocalDistinct n (pref ++ p) →
      p.Perm (List.finRange (2 * n)) →
      (∀ qS ∈ rest, qS.length = n ∧ qS.Nodup) →
      ∃ pref' p',
        chainPerms n (pref ++ p) rest = pref' ++ p' ∧
        LocalDistinct n (pref' ++ p') ∧
        p'.Perm (List.finRange (2 * n)) ∧
        pref.length + p.length ≤ pref'.length + p'.length ∧
        (∀ qS ∈ rest, ∃ start,
          pref.length + p.length + n ≤ start ∧
          start + n ≤ pref'.length + p'.length ∧
          ((pref' ++ p').drop start).take n = qS) := by
  intro rest
  induction rest with
  | nil =>
    intro pref p hdist hp _
    exact ⟨pref, p, rfl, hdist, hp, le_rfl, fun _ h ↦ by simp at h⟩
  | cons qS rest ih =>
    intro pref p hdist hp hrest
    have hqS := hrest qS (List.mem_cons_self)
    have hrest' : ∀ l ∈ rest, l.length = n ∧ l.Nodup :=
      fun l hl ↦ hrest l (List.mem_cons_of_mem qS hl)
    have hp_len : p.length = 2 * n := by rw [hp.length_eq, List.length_finRange]
    have hdrop : (pref ++ p).drop ((pref ++ p).length - 2 * n) = p := by
      rw [List.length_append, hp_len, Nat.add_sub_cancel, List.drop_left]
    have hdist1 : LocalDistinct n ((pref ++ p) ++ nextPerm n p qS) :=
      localDistinct_append_nextPerm n hdist hp hqS.1 hqS.2
    have hperm1 : (nextPerm n p qS).Perm (List.finRange (2 * n)) :=
      nextPerm_perm n hp hqS.2
    obtain ⟨pref', p', heq, hdist', hp', hlen', hsub⟩ :=
      ih (pref ++ p) (nextPerm n p qS) hdist1 hperm1 hrest'
    have hq_len : (nextPerm n p qS).length = 2 * n := by
      rw [hperm1.length_eq, List.length_finRange]
    have hpref_len : (pref ++ p).length = pref.length + p.length := List.length_append
    refine ⟨pref', p', ?_, hdist', hp', ?_, ?_⟩
    · simp only [chainPerms, hdrop]; exact heq
    · rw [hpref_len] at hlen'; omega
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · obtain ⟨tail, htail⟩ := chainPerms_prefix n ((pref ++ p) ++ nextPerm n p l) rest
        have htail' : pref' ++ p' = (pref ++ p) ++ (nextPerm n p l ++ tail) := by
          rw [← List.append_assoc, ← htail, ← heq]
        refine ⟨pref.length + p.length + n, le_rfl, ?_, ?_⟩
        · have htot : (pref' ++ p').length = ((pref ++ p) ++ (nextPerm n p l ++ tail)).length :=
            congrArg List.length htail'
          simp only [List.length_append, hq_len] at htot
          omega
        · rw [htail']
          have hdrop1 :
              ((pref ++ p) ++ (nextPerm n p l ++ tail)).drop (pref.length + p.length + n) =
                (nextPerm n p l ++ tail).drop n := by
            have hidx : pref.length + p.length + n = (pref ++ p).length + n := by rw [hpref_len]
            rw [hidx, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
              List.nil_append, Nat.add_sub_cancel_left]
          have hdrop2 : (nextPerm n p l ++ tail).drop n =
              (nextPerm n p l).drop n ++ tail := by
            rw [List.drop_append, show n - (nextPerm n p l).length = 0 by rw [hq_len]; omega,
              List.drop_zero]
          rw [hdrop1, hdrop2, (nextPerm_take_drop n hp hqS.1 hqS.2).2,
            List.take_append_of_le_length hqS.1.symm.le, List.take_of_length_le hqS.1.le]
      · obtain ⟨start, hs1, hs2, hs3⟩ := hsub l hl'
        refine ⟨start, ?_, hs2, hs3⟩
        rw [hpref_len] at hs1; omega

private def prop10Part2TailBlock (n : ℕ) : List (Fin (2 * n)) :=
  (List.finRange (n - 1)).map (fun k ↦ (⟨k.1 + 1, by omega⟩ : Fin (2 * n))) ++
    if h0 : 0 < 2 * n then [⟨0, h0⟩] else []

private lemma prop10Part2TailBlock_spec {n : ℕ} (hn : 2 ≤ n) :
    (prop10Part2TailBlock n).length = n ∧
      (prop10Part2TailBlock n).Nodup ∧
      (prop10Part2TailBlock n)[n - 1]'(by
        have h0 : 0 < 2 * n := by omega
        simp [prop10Part2TailBlock, h0]) = ⟨0, by omega⟩ := by
  have h0 : 0 < 2 * n := by omega
  have htb_def : prop10Part2TailBlock n =
      (List.finRange (n - 1)).map (fun k ↦ (⟨k.1 + 1, by omega⟩ : Fin (2 * n))) ++
        [⟨0, h0⟩] := by
    simp [prop10Part2TailBlock, h0]
  have hlen : (prop10Part2TailBlock n).length = n := by
    rw [htb_def, List.length_append, List.length_map, List.length_finRange, List.length_singleton]
    omega
  refine ⟨hlen, ?_, ?_⟩
  · rw [htb_def, List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · refine List.Nodup.map (fun a b h ↦ ?_) (List.nodup_finRange (n - 1))
      have h' := congrArg Fin.val h; dsimp at h'; exact Fin.ext (by omega)
    · intro a ha b hb heq
      rw [List.mem_map] at ha
      rw [List.mem_singleton] at hb
      obtain ⟨k, _, rfl⟩ := ha
      rw [hb] at heq
      have h' := congrArg Fin.val heq; dsimp at h'; omega
  · have hleft_len :
        ((List.finRange (n - 1)).map
          (fun k ↦ (⟨k.1 + 1, by omega⟩ : Fin (2 * n)))).length = n - 1 := by
      simp
    have hidx : (prop10Part2TailBlock n)[n - 1]'(by rw [hlen]; omega) =
        ((List.finRange (n - 1)).map
          (fun k ↦ (⟨k.1 + 1, by omega⟩ : Fin (2 * n))) ++ [⟨0, h0⟩])[n - 1]'(by
            rw [List.length_append, hleft_len, List.length_singleton]; omega) :=
      List.getElem_of_eq htb_def _
    rw [hidx, List.getElem_append_right (by rw [hleft_len])]
    simp [hleft_len]

/-- Explicit locally-distinct clique sequence on `Fin (2 * n)` starting and ending at `0` such
that every `n`-element subset of `Fin (2 * n)` appears as a contiguous `n`-element block strictly
before the final `2 * n` entries. -/
noncomputable def prop10Part2CliqueChain (n : ℕ) : List (Fin (2 * n)) :=
  let subs : List (List (Fin (2 * n))) :=
    (Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).toList.map Finset.toList
  chainPerms n (List.finRange (2 * n)) (subs ++ [prop10Part2TailBlock n])

private lemma prop10Part2CliqueChain_spec {n : ℕ} (hn : 2 ≤ n) :
    LocalDistinct n (prop10Part2CliqueChain n) ∧
      2 * n ≤ (prop10Part2CliqueChain n).length ∧
      (prop10Part2CliqueChain n)[0]'(by
        have : 2 * n ≤ (prop10Part2CliqueChain n).length := by
          obtain ⟨tail, htail⟩ := chainPerms_prefix n (List.finRange (2 * n))
            ((Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).toList.map
              Finset.toList ++ [prop10Part2TailBlock n])
          change 2 * n ≤ (chainPerms n (List.finRange (2 * n)) _).length
          rw [htail, List.length_append, List.length_finRange]; omega
        omega) = ⟨0, by omega⟩ ∧
      (prop10Part2CliqueChain n)[(prop10Part2CliqueChain n).length - 1]'(by
        have : 2 * n ≤ (prop10Part2CliqueChain n).length := by
          obtain ⟨tail, htail⟩ := chainPerms_prefix n (List.finRange (2 * n))
            ((Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).toList.map
              Finset.toList ++ [prop10Part2TailBlock n])
          change 2 * n ≤ (chainPerms n (List.finRange (2 * n)) _).length
          rw [htail, List.length_append, List.length_finRange]; omega
        omega) = ⟨0, by omega⟩ ∧
      ∀ S : Finset (Fin (2 * n)), S.card = n →
        ∃ start, 2 * n + n ≤ start ∧ start + n < (prop10Part2CliqueChain n).length ∧
          ((prop10Part2CliqueChain n).drop start).take n = S.toList := by
  let subs : List (List (Fin (2 * n))) :=
    (Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n)))).toList.map Finset.toList
  have hsubs : ∀ qS ∈ subs, qS.length = n ∧ qS.Nodup := fun qS hqS ↦ by
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hqS
    rw [Finset.mem_toList, Finset.mem_powersetCard] at hS
    exact ⟨by rw [Finset.length_toList, hS.2], S.nodup_toList⟩
  have htail_mem := prop10Part2TailBlock_spec hn
  have htb_len : (prop10Part2TailBlock n).length = n := htail_mem.1
  have hL_eq : prop10Part2CliqueChain n =
      chainPerms n (chainPerms n (List.finRange (2 * n)) subs) [prop10Part2TailBlock n] := by
    dsimp only [prop10Part2CliqueChain]
    exact chainPerms_append n (List.finRange (2 * n)) subs [prop10Part2TailBlock n]
  obtain ⟨pref1, p1, hmid_eq, hdist1, hp1, _, hsub1⟩ :=
    chainPerms_spec n subs [] (List.finRange (2 * n)) (localDistinct_finRange n)
      (List.Perm.refl _) hsubs
  rw [List.nil_append] at hmid_eq
  rw [List.length_nil, zero_add] at hsub1
  have hp1_len : p1.length = 2 * n := by rw [hp1.length_eq, List.length_finRange]
  have hdrop1 : (pref1 ++ p1).drop ((pref1 ++ p1).length - 2 * n) = p1 := by
    rw [List.length_append, hp1_len, Nat.add_sub_cancel, List.drop_left]
  set qEnd := nextPerm n p1 (prop10Part2TailBlock n)
  have hqEnd_perm : qEnd.Perm (List.finRange (2 * n)) := nextPerm_perm n hp1 htail_mem.2.1
  have hqEnd_len : qEnd.length = 2 * n := by rw [hqEnd_perm.length_eq, List.length_finRange]
  have hqEnd_drop : qEnd.drop n = prop10Part2TailBlock n :=
    (nextPerm_take_drop n hp1 htb_len htail_mem.2.1).2
  have hL_split : prop10Part2CliqueChain n = (pref1 ++ p1) ++ qEnd := by
    rw [hL_eq, hmid_eq]
    simp only [chainPerms, hdrop1, qEnd]
  have hdistL : LocalDistinct n (prop10Part2CliqueChain n) := by
    rw [hL_split]
    exact localDistinct_append_nextPerm n hdist1 hp1 htb_len htail_mem.2.1
  have hL_len_ge : 2 * n ≤ (prop10Part2CliqueChain n).length := by
    rw [hL_split, List.length_append, hqEnd_len]; omega
  obtain ⟨tail0, htail0⟩ := chainPerms_prefix n (List.finRange (2 * n))
    (subs ++ [prop10Part2TailBlock n])
  have hhead0 : (prop10Part2CliqueChain n)[0]'(by omega) = ⟨0, by omega⟩ := by
    have hL0 : prop10Part2CliqueChain n = List.finRange (2 * n) ++ tail0 := htail0
    have hl0 : 0 < (List.finRange (2 * n)).length := by rw [List.length_finRange]; omega
    have heq := List.getElem_of_eq hL0 (by omega : 0 < (prop10Part2CliqueChain n).length)
    rw [heq, List.getElem_append_left hl0, List.getElem_finRange]; rfl
  have hlast0 :
      (prop10Part2CliqueChain n)[(prop10Part2CliqueChain n).length - 1]'(by omega) =
        ⟨0, by omega⟩ := by
    have htot_len : (prop10Part2CliqueChain n).length = pref1.length + p1.length + 2 * n := by
      rw [hL_split, List.length_append, List.length_append, hqEnd_len]
    have hidx : (pref1 ++ p1).length ≤ (prop10Part2CliqueChain n).length - 1 := by
      rw [List.length_append, htot_len]; omega
    have hlen_sub : (prop10Part2CliqueChain n).length - 1 - (pref1 ++ p1).length =
        2 * n - 1 := by
      rw [List.length_append, htot_len]; omega
    have heq := List.getElem_of_eq hL_split (by omega : (prop10Part2CliqueChain n).length - 1 <
      (prop10Part2CliqueChain n).length)
    rw [heq, List.getElem_append_right hidx]
    have hq_idx : qEnd[(prop10Part2CliqueChain n).length - 1 - (pref1 ++ p1).length]'(by
        rw [hqEnd_len]; omega) = (qEnd.drop n)[n - 1]'(by
        rw [hqEnd_drop, htb_len]; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [hq_idx]
    have htd := List.getElem_of_eq hqEnd_drop (i := n - 1) (by rw [hqEnd_drop, htb_len]; omega)
    rw [htd]
    exact htail_mem.2.2
  refine ⟨hdistL, hL_len_ge, hhead0, hlast0, fun S hS ↦ ?_⟩
  have hmemS : S.toList ∈ subs := List.mem_map.mpr
    ⟨S, Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩), rfl⟩
  obtain ⟨start, hs1, hs2, hs3⟩ := hsub1 S.toList hmemS
  have hmid_len : (pref1 ++ p1).length = pref1.length + p1.length := List.length_append
  have h1 : 2 * n + n ≤ start := by simpa [List.length_finRange] using hs1
  have h2 : start + n < (prop10Part2CliqueChain n).length := by
    rw [hL_split, List.length_append, hqEnd_len, hmid_len]; omega
  have htake : ((prop10Part2CliqueChain n).drop start).take n = S.toList := by
    rw [hL_split, ← hmid_eq, List.drop_append_of_le_length (by rw [hmid_eq, hmid_len]; omega),
      hmid_eq, List.take_append_of_le_length (by rw [List.length_drop, hmid_len]; omega), hs3]
  exact ⟨start, h1, h2, htake⟩

/-- Any two entries within distance `< n` in `prop10Part2CliqueChain n` (`n ≥ 2`) are distinct. -/
theorem prop10Part2CliqueChain_localDistinct {n : ℕ} (hn : 2 ≤ n) :
    ∀ i j (hi : i < (prop10Part2CliqueChain n).length)
      (hj : j < (prop10Part2CliqueChain n).length), i < j → j - i < n →
      (prop10Part2CliqueChain n)[i]'hi ≠ (prop10Part2CliqueChain n)[j]'hj :=
  (prop10Part2CliqueChain_spec hn).1

/-- Minimum length bound `2 * n ≤ (prop10Part2CliqueChain n).length` for `n ≥ 2`. -/
theorem prop10Part2CliqueChain_length_ge {n : ℕ} (hn : 2 ≤ n) :
    2 * n ≤ (prop10Part2CliqueChain n).length :=
  (prop10Part2CliqueChain_spec hn).2.1

/-- First entry of `prop10Part2CliqueChain n` equals `0` (`n ≥ 2`). -/
theorem prop10Part2CliqueChain_head {n : ℕ} (hn : 2 ≤ n) :
    (prop10Part2CliqueChain n)[0]'(by
      have := prop10Part2CliqueChain_length_ge hn; omega) = ⟨0, by omega⟩ :=
  (prop10Part2CliqueChain_spec hn).2.2.1

/-- Final entry of `prop10Part2CliqueChain n` equals `0` (`n ≥ 2`). -/
theorem prop10Part2CliqueChain_getLast {n : ℕ} (hn : 2 ≤ n) :
    (prop10Part2CliqueChain n)[(prop10Part2CliqueChain n).length - 1]'(by
      have := prop10Part2CliqueChain_length_ge hn; omega) = ⟨0, by omega⟩ :=
  (prop10Part2CliqueChain_spec hn).2.2.2.1

/-- Every `n`-element subset of `Fin (2 * n)` occurs as a contiguous `n`-element block in
`prop10Part2CliqueChain n` starting at some `start ≥ 3 * n` with `start + n < length`. -/
theorem prop10Part2CliqueChain_covers {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin (2 * n)))
    (hS : S.card = n) :
    ∃ start, 2 * n + n ≤ start ∧ start + n < (prop10Part2CliqueChain n).length ∧
      ((prop10Part2CliqueChain n).drop start).take n = S.toList :=
  (prop10Part2CliqueChain_spec hn).2.2.2.2 S hS

end Prop10Part2Chain

end Papers.arxiv_2409_04554
