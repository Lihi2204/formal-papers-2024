module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16968.WeinerInvariant

import Mathlib.Tactic.Linarith

/-!
# Downward Matching and Distinct $k$-Mer Updates for Truncated Weiner Descent

Formalizes the downward matching postcondition `MatchPost`, correctness of `matchDown`, absence of
pre-existing full-depth matches on `attach` / `splitEdge`, and exact updates of `kmersCount` in
Theorem `\label{t:compute_rand}` of Shay Golan and Arseny M. Shur, *Expected Density of Random
Minimizers* (`arXiv:2410.16968v1`, `CC BY 4.0`), under standard Lean axioms.

## Main declarations

- **Downward match specification**: `MatchPost`, `wf_depth_le_newDepth`, `matchDown_spec_aux`.
- **Novelty and $k$-mer updates**: `not_exists_node_eq_newStr_of_attach`,
  `not_exists_node_eq_newStr_of_splitEdge`, `kmers_of_hitLeaf`, `kmers_of_newLeaf`.

## Source correspondence

Corresponds to the downward search and $k$-mer novelty case analysis in the proof of Theorem
`\label{t:compute_rand}` (Section 2, lines 199–235) of `arxiv.tex`
(`arXiv:2410.16968v1`).

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2410_16968

section MatchDownAndKMers

/-- Postcondition of `matchDown` after pushing `a` onto `st.chars`. -/
@[expose] def MatchPost {σ : ℕ} (st : TruncSuffixState σ) (k : ℕ) (a : Fin σ) :
    MatchOutcome σ → Prop
  | .hitLeaf z =>
    let chars := st.chars.push a
    let newPos := chars.size
    let newDepth := min (newPos + 1) k
    ∃ (hz : z < st.nodes.size),
      (st.nodes[z]'hz).depth = newDepth ∧
      truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth =
        truncLabel chars newPos newDepth
  | .attach pCur =>
    let chars := st.chars.push a
    let newPos := chars.size
    let newDepth := min (newPos + 1) k
    ∃ (hp : pCur < st.nodes.size),
      (st.nodes[pCur]'hp).depth < newDepth ∧
      truncLabel st.chars (st.nodes[pCur]'hp).pos (st.nodes[pCur]'hp).depth =
        (truncLabel chars newPos newDepth).take (st.nodes[pCur]'hp).depth ∧
      (st.nodes[pCur]'hp).children.get (suffixCharAt chars newPos (st.nodes[pCur]'hp).depth) = none
  | .splitEdge pCur q dSplit =>
    let chars := st.chars.push a
    let newPos := chars.size
    ∃ (hp : pCur < st.nodes.size) (hq : q < st.nodes.size),
      0 < q ∧ pCur ≠ q ∧
      (st.nodes[q]'hq).parent = some pCur ∧
      (st.nodes[pCur]'hp).children.get (st.nodes[q]'hq).firstChar = some q ∧
      (st.nodes[pCur]'hp).depth < dSplit ∧ dSplit < (st.nodes[q]'hq).depth ∧
      (truncLabel st.chars (st.nodes[q]'hq).pos (st.nodes[q]'hq).depth).take dSplit =
        (truncLabel chars newPos (min (newPos + 1) k)).take dSplit ∧
      suffixCharAt chars newPos dSplit ≠ suffixCharAt chars (st.nodes[q]'hq).pos dSplit

/-- Every existing node depth is at most `min ((st.chars.push a).size + 1) k`. -/
theorem wf_depth_le_newDepth {σ k : ℕ} {st : TruncSuffixState σ} (hwf : WFTruncState k st)
    (a : Fin σ) {u : ℕ} (hu : u < st.nodes.size) :
    (st.nodes[u]'hu).depth ≤ min ((st.chars.push a).size + 1) k := by
  have hd := wf_depth_le_min hwf hu
  have hp := hwf.pos_le u hu
  have hsz : (st.chars.push a).size = st.chars.size + 1 := Array.size_push a
  omega

/-- Mutual specification of `matchDown` at explicit nodes (`edgeOpt = none`) and along edges
(`edgeOpt = some (q, d)`), establishing `MatchPost` within fuel `2 * k + 1`. -/
theorem matchDown_spec_aux {σ k : ℕ} {st : TruncSuffixState σ} (hwf : WFTruncState k st)
    (a : Fin σ) :
    let chars := st.chars.push a
    let newPos := chars.size
    let newDepth := min (newPos + 1) k
    let newStr := truncLabel chars newPos newDepth
    ∀ (fuel : ℕ),
      (∀ (pCur : ℕ) (hp : pCur < st.nodes.size),
        truncLabel st.chars (st.nodes[pCur]'hp).pos (st.nodes[pCur]'hp).depth =
          newStr.take (st.nodes[pCur]'hp).depth →
        2 * (newDepth - (st.nodes[pCur]'hp).depth) + 1 ≤ fuel →
        MatchPost st k a (matchDown chars st.nodes newPos newDepth pCur none fuel).1) ∧
      (∀ (pCur q d : ℕ) (hp : pCur < st.nodes.size) (hq : q < st.nodes.size),
        0 < q → pCur ≠ q →
        (st.nodes[q]'hq).parent = some pCur →
        (st.nodes[pCur]'hp).children.get (st.nodes[q]'hq).firstChar = some q →
        (st.nodes[pCur]'hp).depth < d → d ≤ (st.nodes[q]'hq).depth →
        (truncLabel st.chars (st.nodes[q]'hq).pos (st.nodes[q]'hq).depth).take d =
          newStr.take d →
        (newDepth - d) + (newDepth - (st.nodes[q]'hq).depth) + 2 ≤ fuel →
        MatchPost st k a (matchDown chars st.nodes newPos newDepth pCur (some (q, d)) fuel).1) := by
  intro chars newPos newDepth newStr fuel
  induction fuel with
  | zero =>
    exact ⟨fun _ _ _ hf ↦ by omega, fun _ _ _ _ _ _ _ _ _ _ _ _ hf ↦ by omega⟩
  | succ fuel ih =>
    refine ⟨?_, ?_⟩
    · intro pCur hp hpref hfuel
      have hget : st.nodes[pCur]? = some (st.nodes[pCur]'hp) := Array.getElem?_eq_getElem hp
      have hle_nd : (st.nodes[pCur]'hp).depth ≤ newDepth := wf_depth_le_newDepth hwf a hp
      rw [matchDown_none_succ]
      simp only [hget]
      split_ifs with hlt
      · cases hc : (st.nodes[pCur]'hp).children.get
            (suffixCharAt chars newPos (st.nodes[pCur]'hp).depth) with
        | none =>
          exact ⟨hp, hlt, hpref, hc⟩
        | some q =>
          dsimp only
          obtain ⟨hq0, hq, hq_par, hq_fc⟩ := hwf.child_spec pCur hp _ q hc
          obtain ⟨p', hp', hp'_par, hp'_lt, hp'_lbl, hp'_fc, _⟩ :=
            (hwf.nonroot_spec q hq hq0).2.2
          have hp'_eq : p' = pCur := Option.some.inj (hp'_par.symm.trans hq_par)
          subst p'
          have hne_pq : pCur ≠ q := fun heq ↦ by subst heq; omega
          have hq_le_nd : (st.nodes[q]'hq).depth ≤ newDepth := wf_depth_le_newDepth hwf a hq
          have htake1 : (truncLabel st.chars (st.nodes[q]'hq).pos (st.nodes[q]'hq).depth).take
              ((st.nodes[pCur]'hp).depth + 1) =
              newStr.take ((st.nodes[pCur]'hp).depth + 1) := by
            apply List.ext_getElem (by
              rw [List.length_take, List.length_take, length_truncLabel, length_truncLabel]; omega)
            intro i hi1 hi2
            rw [List.getElem_take, List.getElem_take]
            by_cases hip : i < (st.nodes[pCur]'hp).depth
            · have h1 := congrArg (fun l ↦ l[i]?) hp'_lbl
              have h2 := congrArg (fun l ↦ l[i]?) hpref
              rw [List.getElem?_take_of_lt hip,
                List.getElem?_eq_getElem (by rw [length_truncLabel]; omega),
                List.getElem?_eq_getElem (by rw [length_truncLabel]; omega)] at h1
              rw [List.getElem?_take_of_lt hip,
                List.getElem?_eq_getElem (by rw [length_truncLabel]; omega),
                List.getElem?_eq_getElem (by rw [length_truncLabel]; omega)] at h2
              exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
            · have hieq : i = (st.nodes[pCur]'hp).depth := by
                rw [List.length_take, length_truncLabel] at hi1; omega
              subst hieq
              simp only [getElem_truncLabel, newStr]
              rw [← hp'_fc, hq_fc]
          exact ih.2 pCur q ((st.nodes[pCur]'hp).depth + 1) hp hq hq0 hne_pq hq_par
            (by rw [hq_fc]; exact hc) (by omega) (by omega) htake1 (by omega)
      · have heq : (st.nodes[pCur]'hp).depth = newDepth := by omega
        refine ⟨hp, heq, ?_⟩
        rw [hpref, heq, List.take_of_length_le (by simp [newStr])]
    · intro pCur q d hp hq hq0 hne_pq hq_par hq_ch hpd hdq htake hfuel
      have hget : st.nodes[q]? = some (st.nodes[q]'hq) := Array.getElem?_eq_getElem hq
      have hq_le_nd : (st.nodes[q]'hq).depth ≤ newDepth := wf_depth_le_newDepth hwf a hq
      rw [matchDown_some_succ]
      simp only [hget]
      by_cases hcond : (decide (d < (st.nodes[q]'hq).depth) && decide (d < newDepth)) = true
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        have hd_lt_q : d < (st.nodes[q]'hq).depth := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
        have hd_lt_nd : d < newDepth := by omega
        by_cases hmis : (suffixCharAt chars newPos d !=
            suffixCharAt chars (st.nodes[q]'hq).pos d) = true
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmis h]
          have hne_ch : suffixCharAt chars newPos d ≠
              suffixCharAt chars (st.nodes[q]'hq).pos d := by simpa [bne_iff_ne] using hmis
          exact ⟨hp, hq, hq0, hne_pq, hq_par, hq_ch, hpd, hd_lt_q, htake, hne_ch⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmis]
          dsimp only
          have heq_ch : suffixCharAt chars newPos d =
              suffixCharAt st.chars (st.nodes[q]'hq).pos d := by
            have h1 : suffixCharAt chars newPos d =
                suffixCharAt chars (st.nodes[q]'hq).pos d := by
              simpa [bne_iff_ne] using hmis
            rw [h1, suffixCharAt_push_of_le st.chars a (hwf.pos_le q hq) d]
          have htake_succ :
              (truncLabel st.chars (st.nodes[q]'hq).pos (st.nodes[q]'hq).depth).take (d + 1) =
              newStr.take (d + 1) := by
            apply List.ext_getElem (by
              rw [List.length_take, List.length_take, length_truncLabel, length_truncLabel]; omega)
            intro i hi1 hi2
            rw [List.getElem_take, List.getElem_take]
            by_cases hid : i < d
            · have h1 := congrArg (fun l ↦ l[i]?) htake
              rw [List.getElem?_take_of_lt hid, List.getElem?_take_of_lt hid,
                List.getElem?_eq_getElem (by rw [length_truncLabel]; omega),
                List.getElem?_eq_getElem (by rw [length_truncLabel]; omega)] at h1
              exact Option.some.inj h1
            · have hieq : i = d := by rw [List.length_take] at hi1; omega
              subst hieq
              simp [newStr, heq_ch]
          exact ih.2 pCur q (d + 1) hp hq hq0 hne_pq hq_par hq_ch (by omega) (by omega)
            htake_succ (by omega)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        have hd_eq : d = (st.nodes[q]'hq).depth := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_lt] at hcond
          rcases hcond with h1 | h1 <;> omega
        have hqlbl : truncLabel st.chars (st.nodes[q]'hq).pos (st.nodes[q]'hq).depth =
            newStr.take (st.nodes[q]'hq).depth := by
          rw [hd_eq, List.take_of_length_le (by simp)] at htake
          exact htake
        split_ifs with hnd_le
        · have hq_eq_nd : (st.nodes[q]'hq).depth = newDepth := by omega
          refine ⟨hq, hq_eq_nd, ?_⟩
          rw [hqlbl, hq_eq_nd, List.take_of_length_le (by simp [newStr])]
        · exact ih.1 q hq hqlbl (by omega)

/-- If `matchDown` finishes with `.attach pCur`, no existing node matches the new full truncated
suffix label. -/
theorem not_exists_node_eq_newStr_of_attach {σ k : ℕ} {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) {pCur : ℕ}
    (hpost : MatchPost st k a (.attach pCur)) :
    ¬ ∃ (z : ℕ) (hz : z < st.nodes.size),
      truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth =
        truncLabel (st.chars.push a) (st.chars.push a).size
          (min ((st.chars.push a).size + 1) k) := by
  rintro ⟨z, hz, hz_lbl⟩
  obtain ⟨hp, hp_lt, hp_lbl, hp_none⟩ := hpost
  have hz_d : (st.nodes[z]'hz).depth = min ((st.chars.push a).size + 1) k := by
    have := congrArg List.length hz_lbl; rwa [length_truncLabel, length_truncLabel] at this
  have hpref : truncLabel st.chars (st.nodes[pCur]'hp).pos (st.nodes[pCur]'hp).depth =
      (truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth).take
        (st.nodes[pCur]'hp).depth := by
    rw [hz_lbl, hp_lbl]
  obtain ⟨q, _, hq_ch, _, _⟩ :=
    child_of_strict_prefix hwf hp hz (hp_lt.trans_eq hz_d.symm) hpref
  have hch_eq : suffixCharAt st.chars (st.nodes[z]'hz).pos (st.nodes[pCur]'hp).depth =
      suffixCharAt (st.chars.push a) (st.chars.push a).size (st.nodes[pCur]'hp).depth := by
    have h1 := congrArg (fun l ↦ l[(st.nodes[pCur]'hp).depth]?) hz_lbl
    rw [List.getElem?_eq_getElem (by rw [length_truncLabel]; omega),
      List.getElem?_eq_getElem (by rw [length_truncLabel]; omega)] at h1
    simpa using h1
  rw [hch_eq, hp_none] at hq_ch
  cases hq_ch

/-- If `matchDown` finishes with `.splitEdge pCur q dSplit`, no existing node matches the new full
truncated suffix label. -/
theorem not_exists_node_eq_newStr_of_splitEdge {σ k : ℕ} {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) {pCur q dSplit : ℕ}
    (hpost : MatchPost st k a (.splitEdge pCur q dSplit)) :
    ¬ ∃ (z : ℕ) (hz : z < st.nodes.size),
      truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth =
        truncLabel (st.chars.push a) (st.chars.push a).size
          (min ((st.chars.push a).size + 1) k) := by
  rintro ⟨z, hz, hz_lbl⟩
  obtain ⟨hp, hq, hq0, _, hq_par, hq_ch, hpd, hdq, htake, hmis⟩ := hpost
  have hz_d : (st.nodes[z]'hz).depth = min ((st.chars.push a).size + 1) k := by
    have := congrArg List.length hz_lbl; rwa [length_truncLabel, length_truncLabel] at this
  have hq_le_nd : (st.nodes[q]'hq).depth ≤ min ((st.chars.push a).size + 1) k :=
    wf_depth_le_newDepth hwf a hq
  obtain ⟨p', hp', hp'_par, _, hp'_lbl, hp'_fc, _⟩ := (hwf.nonroot_spec q hq hq0).2.2
  have hp'_eq : p' = pCur := Option.some.inj (hp'_par.symm.trans hq_par)
  subst p'
  have hp_lbl : truncLabel st.chars (st.nodes[pCur]'hp).pos (st.nodes[pCur]'hp).depth =
      (truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth).take
        (st.nodes[pCur]'hp).depth := by
    rw [hz_lbl, hp'_lbl]
    have h1 := congrArg (List.take (st.nodes[pCur]'hp).depth) htake
    simpa [List.take_take, Nat.min_eq_left hpd.le] using h1
  obtain ⟨q', hq', hq'_ch, _, hq'_lbl⟩ := child_of_strict_prefix hwf hp hz
    (lt_of_lt_of_le (lt_trans hpd hdq) (hq_le_nd.trans_eq hz_d.symm)) hp_lbl
  have hfc_eq : suffixCharAt st.chars (st.nodes[z]'hz).pos (st.nodes[pCur]'hp).depth =
      (st.nodes[q]'hq).firstChar := by
    have h1 := congrArg (fun l ↦ l[(st.nodes[pCur]'hp).depth]?) htake
    rw [List.getElem?_take_of_lt hpd, List.getElem?_take_of_lt hpd, ← hz_lbl,
      List.getElem?_eq_getElem (by rw [length_truncLabel]; omega),
      List.getElem?_eq_getElem (by rw [length_truncLabel]; omega)] at h1
    simp only [Option.some.injEq, getElem_truncLabel] at h1
    rw [hp'_fc, h1]
  rw [hfc_eq, hq_ch] at hq'_ch
  injection hq'_ch with hqq'
  subst hqq'
  have hchar := congrArg (fun l ↦ l[dSplit]?) hq'_lbl
  rw [hz_lbl, List.getElem?_take_of_lt hdq,
    List.getElem?_eq_getElem (by rw [length_truncLabel]; omega),
    List.getElem?_eq_getElem (by rw [length_truncLabel]; omega)] at hchar
  simp only [Option.some.injEq, getElem_truncLabel] at hchar
  rw [← suffixCharAt_push_of_le st.chars a (hwf.pos_le q hq) dSplit] at hchar
  exact hmis hchar.symm

private lemma kmerFinset_snoc_eq_insert {σ k m : ℕ} (hk : k ≤ m) (u : WordLen σ m) (a : Fin σ) :
    kmerFinset k (u.snoc a) (by omega) =
      insert (kmerAt k (u.snoc a) (m + 1 - k) (by omega)) (kmerFinset k u hk) := by
  have hk0 : ∀ {j : ℕ} (hj : j < m + 1 - k),
      kmerAt k (u.snoc a) j (by omega) = kmerAt k u j (by omega) := by
    intro j hj
    ext1
    simp only [val_kmerAt, sliceAt_def, WordLen.snoc_val]
    have hdrop : k ≤ (u.1.drop j).length := by simp [u.2]; omega
    rw [List.drop_append_of_le_length (by rw [u.2]; omega), List.take_append_of_le_length hdrop]
  ext x
  rw [mem_kmerFinset, Finset.mem_insert, mem_kmerFinset]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hlt : j.1 < m + 1 - k
    · exact Or.inr ⟨⟨j.1, by omega⟩, (hk0 hlt).symm⟩
    · have hjeq : j.1 = m + 1 - k := by have := j.isLt; omega
      exact Or.inl (by ext1; simp [hjeq])
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨⟨m + 1 - k, by omega⟩, rfl⟩
    · have hlt : j.1 < m + 1 - k := by have := j.isLt; omega
      exact ⟨⟨j.1, by omega⟩, hk0 hlt⟩

private def arrayWord {σ : ℕ} (chars : Array (Fin σ)) : WordLen σ chars.size :=
  ⟨chars.toList, Array.length_toList⟩

@[simp]
private lemma arrayWord_val {σ : ℕ} (chars : Array (Fin σ)) :
    (arrayWord chars).1 = chars.toList := rfl

private lemma getElem_truncLabel_eq_kmerAt {σ k : ℕ} (chars : Array (Fin σ)) {j : ℕ}
    (hkj : k ≤ j) (hj : j ≤ chars.size) {d : ℕ} (hd : d < k) :
    (truncLabel chars j k)[d]'(by simp [hd]) =
      ((kmerAt k (arrayWord chars) (j - k) (by omega)).1[k - 1 - d]'(by simp; omega)).castSucc := by
  rw [getElem_truncLabel, suffixCharAt_eq_of_lt_le chars (by omega) hj]
  congr 1
  simp only [val_kmerAt, getElem_sliceAt, arrayWord_val, Array.getElem_toList]
  congr 1; omega

private lemma truncLabel_eq_newStr_iff_kmerAt_eq {σ k : ℕ} (chars : Array (Fin σ)) (a : Fin σ)
    {j : ℕ} (hkj : k ≤ j) (hj : j ≤ chars.size) :
    truncLabel chars j k = truncLabel (chars.push a) (chars.size + 1) k ↔
      kmerAt k (arrayWord chars) (j - k) (by omega) =
        kmerAt k ((arrayWord chars).snoc a) (chars.size + 1 - k) (by omega) := by
  constructor
  · intro heq
    apply WordLen.ext_getElem
    intro i hi
    have hd : k - 1 - i < k := by omega
    have h1 := getElem_truncLabel_eq_kmerAt chars hkj hj hd
    have h2 := getElem_truncLabel_eq_kmerAt (chars.push a) (j := chars.size + 1) (by omega)
      (by simp) hd
    have heqi := congrArg (fun l ↦ l[k - 1 - i]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega)] at heqi
    have h3 : ((kmerAt k (arrayWord chars) (j - k)
        (by omega)).1[k - 1 - (k - 1 - i)]'(by simp; omega)).castSucc =
        ((kmerAt k (arrayWord (chars.push a)) (chars.size + 1 - k)
          (by simp; omega)).1[k - 1 - (k - 1 - i)]'(by simp; omega)).castSucc := by
      rw [← h1, ← h2]
      exact Option.some.inj heqi
    have h4 := Fin.castSucc_injective _ h3
    have hidx : k - 1 - (k - 1 - i) = i := by omega
    simp only [val_kmerAt, getElem_sliceAt, hidx, arrayWord_val, WordLen.snoc_val,
      Array.toList_push] at h4 ⊢
    exact h4
  · intro heq
    apply List.ext_getElem (by simp)
    intro d hd1 _
    have hd : d < k := by simpa using hd1
    rw [getElem_truncLabel_eq_kmerAt chars hkj hj hd,
      getElem_truncLabel_eq_kmerAt (chars.push a) (by omega) (by simp) hd]
    congr 1
    have h1 := congrArg (fun w ↦ w.1[k - 1 - d]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega)] at h1
    have h2 := Option.some.inj h1
    simp only [val_kmerAt, getElem_sliceAt, arrayWord_val, WordLen.snoc_val,
      Array.toList_push] at h2 ⊢
    exact h2

private lemma distinctKMers_wordLen_self {σ k : ℕ} (v : WordLen σ k) :
    distinctKMers k v le_rfl = 1 := by
  have heq : kmerFinset k v le_rfl = {kmerAt k v 0} := by
    ext x
    rw [mem_kmerFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      have hj0 : j.1 = 0 := by have := j.isLt; omega
      ext1; simp [hj0]
    · rintro rfl
      exact ⟨⟨0, by omega⟩, rfl⟩
  rw [distinctKMers_def, heq, Finset.card_singleton]

/-- Equality of `distinctKMers` for any two `WordLen` wrappers sharing the same underlying list. -/
theorem distinctKMers_eq_of_val_eq {σ m₁ m₂ k : ℕ} {u₁ : WordLen σ m₁} {u₂ : WordLen σ m₂}
    (h : u₁.1 = u₂.1) (hk₁ : k ≤ m₁) (hk₂ : k ≤ m₂) :
    distinctKMers k u₁ hk₁ = distinctKMers k u₂ hk₂ := by
  rw [distinctKMers_eq_subwordComplexity, distinctKMers_eq_subwordComplexity, h]

private lemma not_exists_pos_lt_k_eq_newStr {σ k : ℕ} (hk : 1 ≤ k) (chars : Array (Fin σ))
    (a : Fin σ) (hkm : k ≤ (chars.push a).size) {pos D : ℕ} (hpos : pos < k) :
    truncLabel chars pos D ≠ truncLabel (chars.push a) (chars.push a).size k := by
  intro heq
  have hlen := congrArg List.length heq
  rw [length_truncLabel, length_truncLabel] at hlen
  have hk_le : k ≤ D := hlen.symm.le
  have hch := congrArg (fun l ↦ l[k - 1]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_truncLabel]; omega),
    List.getElem?_eq_getElem (by rw [length_truncLabel]; omega)] at hch
  simp only [Option.some.injEq, getElem_truncLabel] at hch
  rw [suffixCharAt_eq_last_of_le chars (by omega),
    suffixCharAt_eq_of_lt_le (chars.push a) (by omega) le_rfl] at hch
  exact (Fin.castSucc_ne_last _) hch.symm

/-- Exact `kmersCount` invariant preservation when `matchDown` hits an existing leaf. -/
theorem kmers_of_hitLeaf {σ k : ℕ} (hk : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) {z : ℕ} (hz : z < st.nodes.size)
    (hzd : (st.nodes[z]'hz).depth = min ((st.chars.push a).size + 1) k)
    (hzlbl : truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth =
      truncLabel (st.chars.push a) (st.chars.push a).size
        (min ((st.chars.push a).size + 1) k)) :
    ((st.chars.push a).size < k → st.kmersCount = 0) ∧
      ∀ (hkm : k ≤ (st.chars.push a).size),
        st.kmersCount =
          distinctKMers k ⟨(st.chars.push a).toList, Array.length_toList⟩ (by simpa using hkm) := by
  have hz_min := wf_depth_le_min hwf hz
  have hz_pos := hwf.pos_le z hz
  have hsz_push : (st.chars.push a).size = st.chars.size + 1 := Array.size_push a
  have hkm0 : k ≤ st.chars.size := by
    by_contra hlt
    by_cases hpush_lt : (st.chars.push a).size < k
    · omega
    · rw [show min ((st.chars.push a).size + 1) k = k by omega] at hzlbl
      exact not_exists_pos_lt_k_eq_newStr hk st.chars a (by omega) (by omega) hzlbl
  refine ⟨fun hlt ↦ hwf.kmers_lt (by omega), fun hkm ↦ ?_⟩
  have hndk : min ((st.chars.push a).size + 1) k = k := by omega
  have hz_ge_k : k ≤ (st.nodes[z]'hz).pos := by
    by_contra hlt
    rw [hndk] at hzlbl
    exact not_exists_pos_lt_k_eq_newStr hk st.chars a hkm (by omega) hzlbl
  rw [hzd, hndk, hsz_push] at hzlbl
  have hkmer_eq := (truncLabel_eq_newStr_iff_kmerAt_eq st.chars a (j := (st.nodes[z]'hz).pos)
    hz_ge_k hz_pos).mp hzlbl
  have hmem : kmerAt k ((arrayWord st.chars).snoc a) (st.chars.size + 1 - k) (by omega) ∈
      kmerFinset k (arrayWord st.chars) hkm0 :=
    (mem_kmerFinset k (arrayWord st.chars) hkm0 _).mpr
      ⟨⟨(st.nodes[z]'hz).pos - k, by omega⟩, hkmer_eq⟩
  have hcard : distinctKMers k ((arrayWord st.chars).snoc a) (by omega) =
      distinctKMers k (arrayWord st.chars) hkm0 := by
    rw [distinctKMers_def, kmerFinset_snoc_eq_insert hkm0, Finset.insert_eq_of_mem hmem,
      ← distinctKMers_def]
  rw [hwf.kmers_ge hkm0]
  have h1 := distinctKMers_eq_of_val_eq
    (u₁ := (⟨st.chars.toList, Array.length_toList⟩ : WordLen σ st.chars.size))
    (u₂ := arrayWord st.chars) rfl hkm0 hkm0
  have h2 := distinctKMers_eq_of_val_eq
    (u₁ := ((arrayWord st.chars).snoc a))
    (u₂ := (⟨(st.chars.push a).toList, Array.length_toList⟩ : WordLen σ (st.chars.push a).size))
    (by simp) (by omega) hkm
  exact h1.trans (hcard.symm.trans h2)

/-- Exact `kmersCount` invariant preservation when `matchDown` creates a new leaf. -/
theorem kmers_of_newLeaf {σ k : ℕ} (_ : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ)
    (hno : ¬ ∃ (z : ℕ) (hz : z < st.nodes.size),
      truncLabel st.chars (st.nodes[z]'hz).pos (st.nodes[z]'hz).depth =
        truncLabel (st.chars.push a) (st.chars.push a).size
          (min ((st.chars.push a).size + 1) k)) :
    let oldDepth := (st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth
    let nk := if oldDepth == k then st.kmersCount + 1 else st.kmersCount
    ((st.chars.push a).size < k → nk = 0) ∧
      ∀ (hkm : k ≤ (st.chars.push a).size),
        nk = distinctKMers k ⟨(st.chars.push a).toList, Array.length_toList⟩
          (by simpa using hkm) := by
  have hold : (st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth = min (st.chars.size + 1) k :=
    wf_lastLeaf_depth hwf
  have hsz_push : (st.chars.push a).size = st.chars.size + 1 := Array.size_push a
  dsimp only; rw [hold]
  refine ⟨fun hlt ↦ ?_, fun hkm ↦ ?_⟩
  · rw [show (min (st.chars.size + 1) k == k) = false by rw [beq_eq_false_iff_ne]; omega]
    exact hwf.kmers_lt (by omega)
  · rw [show (min (st.chars.size + 1) k == k) = true by rw [beq_iff_eq]; omega]
    simp only [↓reduceIte]
    by_cases hkm0 : k ≤ st.chars.size
    · have hnot_mem : kmerAt k ((arrayWord st.chars).snoc a) (st.chars.size + 1 - k)
          (by omega) ∉ kmerFinset k (arrayWord st.chars) hkm0 := by
        rw [mem_kmerFinset]
        rintro ⟨j, hj⟩
        have hj_le : j.1 + k ≤ st.chars.size := by have := j.isLt; omega
        have htl := (truncLabel_eq_newStr_iff_kmerAt_eq (k := k) st.chars a (j := j.1 + k)
          (Nat.le_add_left k j.1) hj_le).mpr (by simpa using hj)
        obtain ⟨z, hz, hzlbl⟩ := hwf.suffix_complete (j.1 + k) hj_le
        refine hno ⟨z, hz, ?_⟩
        rw [hzlbl, show min (j.1 + k + 1) k = k by omega, hsz_push,
          show min (st.chars.size + 1 + 1) k = k by omega]
        exact htl
      have hcard : distinctKMers k ((arrayWord st.chars).snoc a) (by omega) =
          distinctKMers k (arrayWord st.chars) hkm0 + 1 := by
        rw [distinctKMers_def, kmerFinset_snoc_eq_insert hkm0,
          Finset.card_insert_of_notMem hnot_mem, ← distinctKMers_def]
      rw [hwf.kmers_ge hkm0]
      have h1 := distinctKMers_eq_of_val_eq
        (u₁ := (⟨st.chars.toList, Array.length_toList⟩ : WordLen σ st.chars.size))
        (u₂ := arrayWord st.chars) rfl hkm0 hkm0
      have h2 := distinctKMers_eq_of_val_eq
        (u₁ := ((arrayWord st.chars).snoc a))
        (u₂ := (⟨(st.chars.push a).toList, Array.length_toList⟩ : WordLen σ (st.chars.push a).size))
        (by simp) (by omega) hkm
      rw [h1, ← hcard, h2]
    · have hsz_eq : (st.chars.push a).toList.length = k := by simp; omega
      let v₀ : WordLen σ k := ⟨(st.chars.push a).toList, hsz_eq⟩
      rw [hwf.kmers_lt (by omega), zero_add, ← distinctKMers_wordLen_self v₀]
      exact distinctKMers_eq_of_val_eq
        (u₁ := v₀)
        (u₂ := (⟨(st.chars.push a).toList, Array.length_toList⟩ : WordLen σ (st.chars.push a).size))
        rfl le_rfl hkm

end MatchDownAndKMers

end Papers.arxiv_2410_16968
