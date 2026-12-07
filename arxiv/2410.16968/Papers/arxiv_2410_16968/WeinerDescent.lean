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

public import Papers.arxiv_2410_16968.WeinerExtension

import Mathlib.Tactic.Linarith

/-!
# Edge-Splitting Descent Branch and Full `descendWeiner` / `ascendWeiner` Specification

Formalizes the `splitEdge` branch (`descend_ascend_splitEdge`) and completes the global one-step
invariant and rollback specification (`descend_ascend_wf_spec`, `descendWeiner_wf`,
`ascendWeiner_descendWeiner`) for Theorem `\label{t:compute_rand}` of Shay Golan and Arseny M.
Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v2`, `CC BY 4.0`), under standard
Lean axioms.

## Main declarations

- **Edge-splitting branch**: `descend_ascend_splitEdge`.
- **Full single-step descent and rollback specification**: `descend_ascend_wf_spec`,
  `descendWeiner_wf`, `ascendWeiner_descendWeiner`.

## Source correspondence

Corresponds to the edge-splitting and one-step invariant verification in the proof of Theorem
`\label{t:compute_rand}` (Section 2, lines 199–235) of `arxiv.tex`
(`arXiv:2410.16968v2`).

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2410_16968

section DescentAndRollback

private lemma vector_get_replicate {α : Type*} {n : ℕ} (x : α) (i : Fin n) :
    (Vector.replicate n x).get i = x := by
  simp [Vector.get]

private lemma vector_get_set_same {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (v.set i x).get i = x := by
  simp only [Vector.get, Vector.set]; dsimp only [Fin.cast]; simp

private lemma vector_get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (x : α)
    (h : i ≠ j) :
    (v.set i x).get j = v.get j := by
  have hval : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
  simp only [Vector.get, Vector.set]; dsimp only [Fin.cast]; simp [hval]

private lemma vector_ext_get {α : Type*} {n : ℕ} {v₁ v₂ : Vector α n}
    (h : ∀ i : Fin n, v₁.get i = v₂.get i) : v₁ = v₂ := by
  ext i hi
  exact h ⟨i, hi⟩

private lemma splitLeaf_undo_eq {σ : ℕ} (X nodes2 nodes : Array (TruncNode σ))
    (pCur q : ℕ) (oldQFc qNewFc : Fin (σ + 1))
    (hsz2 : nodes.size < nodes2.size)
    (hXsz : X.size = nodes.size)
    (hXget : ∀ i (hi : i < nodes.size), X[i]'(by omega) = nodes2[i]'(lt_trans hi hsz2))
    (h2get : ∀ i (hi : i < nodes.size), nodes2[i]'(lt_trans hi hsz2) =
      if q = i then { nodes[i]'hi with parent := some nodes.size, firstChar := qNewFc }
      else if pCur = i then
        { nodes[i]'hi with children := (nodes[i]'hi).children.set oldQFc (some nodes.size) }
      else nodes[i]'hi)
    (hq : q < nodes.size) (hne_pq : pCur ≠ q)
    (hq_par : (nodes[q]'hq).parent = some pCur)
    (hq_fc : (nodes[q]'hq).firstChar = oldQFc)
    (hp : pCur < nodes.size)
    (hq_ch : (nodes[pCur]'hp).children.get oldQFc = some q) :
    (setNodeChild X pCur oldQFc (some q)).modify q
      (fun nd ↦ { nd with parent := some pCur, firstChar := oldQFc }) = nodes := by
  apply Array.ext (by simp [hXsz])
  intro i hi1 hi2
  rw [Array.getElem_modify, getElem_setNodeChild]
  by_cases hqi : q = i
  · subst hqi
    simp only [↓reduceIte, hne_pq, hXget q hi2, h2get q hi2]
    rcases hnd_q : nodes[q]'hi2 with ⟨d, pos, par, fc, ch, hl⟩
    simp only [TruncNode.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩ <;> symm
    · simpa [hnd_q] using hq_par
    · simpa [hnd_q] using hq_fc
  · simp only [hqi, ↓reduceIte]
    rw [hXget i hi2, h2get i hi2]
    simp only [hqi, ↓reduceIte]
    by_cases hpi : pCur = i
    · subst hpi
      simp only [↓reduceIte]
      rcases hnd_p : nodes[pCur]'hi2 with ⟨d, pos, par, fc, ch, hl⟩
      simp only [TruncNode.mk.injEq, true_and, and_true]
      apply vector_ext_get; intro c
      by_cases hcfc : oldQFc = c
      · subst hcfc; rw [vector_get_set_same]
        have : ch.get oldQFc = some q := by simpa [hnd_p] using hq_ch
        exact this.symm
      · rw [vector_get_set_ne _ _ hcfc, vector_get_set_ne _ _ hcfc]
    · simp [hpi]

/-- Preservation of `WFTruncState k` and exact rollback in the `splitEdge` branch of
`descendWeiner`. -/
theorem descend_ascend_splitEdge {σ k : ℕ} (hk : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) {uStart pCur q dSplit : ℕ}
    (huS : uStart < st.nodes.size)
    (hnewStr_cons :
      truncLabel (st.chars.push a) (st.chars.push a).size
        (min ((st.chars.push a).size + 1) k) =
        a.castSucc :: truncLabel st.chars st.chars.size (min ((st.chars.size + 1) + 1) k - 1))
    (huS_exact :
      ((st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth < k ∨
        (st.nodes[uStart]'huS).depth + 1 = k) →
        (st.nodes[uStart]'huS).depth + 1 ≤ k ∧
        truncLabel st.chars (st.nodes[uStart]'huS).pos (st.nodes[uStart]'huS).depth =
          truncLabel st.chars st.chars.size (min ((st.chars.size + 1) + 1) k - 1))
    (hm_post : MatchPost st k a (.splitEdge pCur q dSplit)) :
    let chars := st.chars.push a
    let newPos := chars.size
    let newDepth := min (newPos + 1) k
    let oldDepth := (st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth
    let newKmers := if oldDepth == k then st.kmersCount + 1 else st.kmersCount
    let splitIdx := st.nodes.size
    let nlIdx := st.nodes.size + 1
    let oldQFc := (st.nodes[q]'hm_post.2.1).firstChar
    let qNewFc := suffixCharAt chars (st.nodes[q]'hm_post.2.1).pos dSplit
    let nlFc := suffixCharAt chars newPos dSplit
    let au0 := mkTruncNode σ dSplit (st.nodes[q]'hm_post.2.1).pos (some pCur) oldQFc
    let au1 :=
      { au0 with children := (au0.children.set qNewFc (some q)).set nlFc (some nlIdx) }
    let nl := mkTruncNode σ newDepth newPos (some splitIdx) nlFc
    let nodes1 := setNodeChild ((st.nodes.push au1).push nl) pCur oldQFc (some splitIdx)
    let nodes2 := nodes1.modify q fun nd ↦
      { nd with parent := some splitIdx, firstChar := qNewFc }
    let cached := cacheHardLink nodes2 st.nodes.size (some uStart)
      (fun nd ↦ decide (oldDepth < k) || (nd.depth + 1 == k)) a nlIdx
    let resSt : TruncSuffixState σ :=
      { chars := chars, nodes := cached.1, lastLeaf := nlIdx, kmersCount := newKmers }
    WFTruncState k resSt ∧ resSt.chars = chars ∧
      (ascendWeiner resSt
        (.splitLeaf st.lastLeaf st.kmersCount st.nodes.size a pCur q oldQFc cached.2)).1 = st := by
  dsimp only
  obtain ⟨hp, hq, hq0, hne_pq, hq_par, hq_ch, hpd, hdq, htake, hmis⟩ := hm_post
  have hnd_pos : 1 ≤ min ((st.chars.push a).size + 1) k := by omega
  have hkm := kmers_of_newLeaf hk hwf a
    (not_exists_node_eq_newStr_of_splitEdge hwf a
      ⟨hp, hq, hq0, hne_pq, hq_par, hq_ch, hpd, hdq, htake, hmis⟩)
  obtain ⟨p', _, hp'_par, _, hp'_lbl, hp'_fc, _⟩ := (hwf.nonroot_spec q hq hq0).2.2
  have hp'_eq : p' = pCur := Option.some.inj (hp'_par.symm.trans hq_par)
  subst p'
  let oldQFc := (st.nodes[q]'hq).firstChar
  let qNewFc := suffixCharAt (st.chars.push a) (st.nodes[q]'hq).pos dSplit
  let nlFc := suffixCharAt (st.chars.push a) (st.chars.push a).size dSplit
  have hne_newfc : qNewFc ≠ nlFc := Ne.symm hmis
  let au0 := mkTruncNode σ dSplit (st.nodes[q]'hq).pos (some pCur) oldQFc
  let au1 := { au0 with children := ((au0.children.set qNewFc (some q)).set nlFc
      (some (st.nodes.size + 1))) }
  let nl := mkTruncNode σ (min ((st.chars.push a).size + 1) k) (st.chars.push a).size
    (some st.nodes.size) nlFc
  let nodes1 := setNodeChild ((st.nodes.push au1).push nl) pCur oldQFc (some st.nodes.size)
  let nodes2 := nodes1.modify q fun nd ↦
    { nd with parent := some st.nodes.size, firstChar := qNewFc }
  have hsz2 : nodes2.size = st.nodes.size + 2 := by simp [nodes2, nodes1]
  have hnd2_lt : ∀ {u : ℕ} (hu : u < st.nodes.size),
      nodes2[u]'(by rw [hsz2]; omega) =
        if q = u then
          { st.nodes[u]'hu with parent := some st.nodes.size, firstChar := qNewFc }
        else if pCur = u then
          { st.nodes[u]'hu with
            children := ((st.nodes[u]'hu).children.set oldQFc (some st.nodes.size)) }
        else st.nodes[u]'hu := by
    intro u hu
    simp only [nodes2, Array.getElem_modify, nodes1, getElem_setNodeChild]
    rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt hu]
    by_cases hqu : q = u
    · subst hqu; simp [hne_pq]
    · simp [hqu]
  have hnd2_au : nodes2[st.nodes.size]'(by rw [hsz2]; omega) = au1 := by
    simp only [nodes2, Array.getElem_modify, hq.ne, ↓reduceIte, nodes1, getElem_setNodeChild,
      hp.ne]
    rw [Array.getElem_push_lt (by simp), Array.getElem_push_eq]
  have hnd2_nl : nodes2[st.nodes.size + 1]'(by rw [hsz2]; omega) = nl := by
    have hqp1 : q ≠ st.nodes.size + 1 := by omega
    have hpp1 : pCur ≠ st.nodes.size + 1 := by omega
    simp only [nodes2, Array.getElem_modify, hqp1, ↓reduceIte, nodes1, getElem_setNodeChild,
      hpp1]
    have hpush_len : (st.nodes.push au1).size = st.nodes.size + 1 := Array.size_push au1
    simpa [hpush_len] using Array.getElem_push_eq (xs := st.nodes.push au1) (x := nl)
  let nk := if (st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth == k then
      st.kmersCount + 1 else st.kmersCount
  have hdp_lt : ∀ {v : ℕ} (hv : v < st.nodes.size),
      (nodes2[v]'(by rw [hsz2]; omega)).depth = (st.nodes[v]'hv).depth ∧
      (nodes2[v]'(by rw [hsz2]; omega)).pos = (st.nodes[v]'hv).pos ∧
      (nodes2[v]'(by rw [hsz2]; omega)).hardLink = (st.nodes[v]'hv).hardLink := by
    intro v hv; rw [hnd2_lt hv]; split_ifs <;> simp
  have hwfB : WFTruncState k ({
      chars := st.chars.push a, nodes := nodes2,
      lastLeaf := st.nodes.size + 1, kmersCount := nk } : TruncSuffixState σ) :=
    wfTruncState_of_extension hwf a nodes2 (st.nodes.size + 1) nk
      (by rw [hsz2]; omega) (by rw [hsz2]; omega)
      (by
        rw [hnd2_lt (by have := hwf.size_ge; omega)]
        have hq_ne0 : q ≠ 0 := by omega
        simp only [hq_ne0, ↓reduceIte]; split_ifs <;> exact hwf.root_spec.2)
      (fun hu ↦ hdp_lt hu)
      (fun {u} hu hge ↦ by
        by_cases hu_au : u = st.nodes.size
        · subst hu_au; rw [hnd2_au]
          dsimp only [au1, au0]; have := hwf.pos_le q hq
          simp only [mkTruncNode_pos, mkTruncNode_hardLink, Array.size_push]
          exact ⟨by omega, trivial⟩
        · have hu_nl : u = st.nodes.size + 1 := by rw [hsz2] at hu; omega
          subst hu_nl; rw [hnd2_nl]; exact ⟨by simp [nl], rfl⟩)
      (fun u hu hu0 ↦ by
        by_cases hu_lt : u < st.nodes.size
        · by_cases hqu : q = u
          · subst hqu
            obtain ⟨hd0, hdle, _⟩ := hwf.nonroot_spec q hu_lt hq0
            have hau2 : st.nodes.size < nodes2.size := by rw [hsz2]; omega
            refine ⟨by rw [(hdp_lt hu_lt).1]; exact hd0,
              by rw [(hdp_lt hu_lt).1, (hdp_lt hu_lt).2.1]; exact hdle,
              st.nodes.size, hau2, by rw [hnd2_lt hu_lt]; simp,
              by rw [hnd2_au, (hdp_lt hu_lt).1]; exact hdq, ?_, ?_, ?_⟩
            · rw [hnd2_au, (hdp_lt hu_lt).2.1, (hdp_lt hu_lt).1]
              exact (take_truncLabel_of_le _ _ hdq.le).symm
            · rw [(hdp_lt hu_lt).2.1, hnd2_lt hu_lt, hnd2_au]
              simp [au1, au0, qNewFc]
            · rw [hnd2_au, hnd2_lt hu_lt]; simp only [↓reduceIte, au1]
              rw [vector_get_set_ne _ _ hne_newfc.symm, vector_get_set_same]
          · obtain ⟨hd0, hdle, p, hp0, hpar, hplt, hplbl, hfc, hpch⟩ :=
              hwf.nonroot_spec u hu_lt hu0
            have hnu_pf : (nodes2[u]'hu).parent = (st.nodes[u]'hu_lt).parent ∧
                (nodes2[u]'hu).firstChar = (st.nodes[u]'hu_lt).firstChar := by
              rw [hnd2_lt hu_lt]; simp only [hqu, ↓reduceIte]; split_ifs <;> simp
            have hp2 : p < nodes2.size := by rw [hsz2]; omega
            refine ⟨by rw [(hdp_lt hu_lt).1]; exact hd0,
              by rw [(hdp_lt hu_lt).1, (hdp_lt hu_lt).2.1]; exact hdle,
              p, hp2, by rw [hnu_pf.1]; exact hpar,
              by rw [(hdp_lt hp0).1, (hdp_lt hu_lt).1]; exact hplt, ?_, ?_, ?_⟩
            · rw [(hdp_lt hp0).2.1, (hdp_lt hp0).1, (hdp_lt hu_lt).2.1, (hdp_lt hu_lt).1,
                truncLabel_push_of_le st.chars a (hwf.pos_le p hp0),
                truncLabel_push_of_le st.chars a (hwf.pos_le u hu_lt)]
              exact hplbl
            · rw [hnu_pf.2, (hdp_lt hu_lt).2.1, (hdp_lt hp0).1,
                suffixCharAt_push_of_le st.chars a (hwf.pos_le u hu_lt)]
              exact hfc
            · rw [hnu_pf.2, hnd2_lt hp0]
              split_ifs with hqp hpp
              · exact hpch
              · subst hpp
                have hne_fc : oldQFc ≠ (st.nodes[u]'hu_lt).firstChar := by
                  intro heq; rw [← heq, hq_ch] at hpch
                  injection hpch with hqu'; exact hqu hqu'
                rw [vector_get_set_ne _ _ hne_fc]; exact hpch
              · exact hpch
        · by_cases hu_au : u = st.nodes.size
          · subst hu_au
            obtain ⟨_, hq_dle, _⟩ := hwf.nonroot_spec q hq hq0
            have hp2 : pCur < nodes2.size := by rw [hsz2]; omega
            refine ⟨by rw [hnd2_au]; dsimp [au1, au0]; omega,
              by rw [hnd2_au]; dsimp [au1, au0]; omega,
              pCur, hp2, by rw [hnd2_au]; rfl,
              by rw [(hdp_lt hp).1, hnd2_au]; exact hpd, ?_, ?_, ?_⟩
            · rw [(hdp_lt hp).2.1, (hdp_lt hp).1, hnd2_au]; dsimp only [au1, au0]
              rw [mkTruncNode_pos, mkTruncNode_depth,
                truncLabel_push_of_le st.chars a (hwf.pos_le pCur hp),
                truncLabel_push_of_le st.chars a (hwf.pos_le q hq), hp'_lbl,
                ← take_truncLabel_of_le st.chars (st.nodes[q]'hq).pos hdq.le,
                List.take_take, Nat.min_eq_left hpd.le]
            · rw [hnd2_au, (hdp_lt hp).1]; dsimp only [au1, au0]
              rw [mkTruncNode_firstChar, mkTruncNode_pos,
                suffixCharAt_push_of_le st.chars a (hwf.pos_le q hq)]; exact hp'_fc
            · rw [hnd2_au, hnd2_lt hp]
              simp [hne_pq.symm, au1, au0, vector_get_set_same]
          · have hu_nl : u = st.nodes.size + 1 := by rw [hsz2] at hu; omega
            subst hu_nl
            have hau2 : st.nodes.size < nodes2.size := by rw [hsz2]; omega
            have hq_le_nd : (st.nodes[q]'hq).depth ≤ min ((st.chars.push a).size + 1) k :=
              wf_depth_le_newDepth hwf a hq
            refine ⟨by rw [hnd2_nl]; exact hnd_pos,
              by rw [hnd2_nl]; simp [nl],
              st.nodes.size, hau2, by rw [hnd2_nl]; rfl,
              by rw [hnd2_au, hnd2_nl]; dsimp [au1, au0, nl]; omega, ?_, ?_, ?_⟩
            · rw [hnd2_au, hnd2_nl]; dsimp only [au1, au0, nl]
              rw [mkTruncNode_pos, mkTruncNode_depth, mkTruncNode_pos, mkTruncNode_depth,
                truncLabel_push_of_le st.chars a (hwf.pos_le q hq),
                ← take_truncLabel_of_le st.chars (st.nodes[q]'hq).pos hdq.le]
              exact htake
            · rw [hnd2_nl, hnd2_au]; rfl
            · rw [hnd2_nl, hnd2_au]; simp [au1, nl, vector_get_set_same])
      (fun p hp0 c r hget ↦ by
        by_cases hp_lt0 : p < st.nodes.size
        · rw [hnd2_lt hp_lt0] at hget
          by_cases hsplit_ch : q ≠ p ∧ pCur = p ∧ oldQFc = c
          · rcases hsplit_ch with ⟨hqne, rfl, rfl⟩
            simp only [hqne, ↓reduceIte, vector_get_set_same, Option.some.injEq] at hget
            subst hget
            exact ⟨by have := hwf.size_ge; omega, by rw [hsz2]; omega,
              by rw [hnd2_au]; rfl, by rw [hnd2_au]; rfl⟩
          · have hget0 : (st.nodes[p]'hp_lt0).children.get c = some r ∧ q ≠ r := by
              by_cases hqp : q = p
              · subst hqp; simp only [↓reduceIte] at hget
                obtain ⟨hr0, hr_lt, hrpar, _⟩ := hwf.child_spec q hp_lt0 c r hget
                refine ⟨hget, fun heq ↦ ?_⟩
                subst heq
                obtain ⟨p'', _, hp''_par, hp''_lt, _⟩ := (hwf.nonroot_spec q hr_lt hr0).2.2
                have := Option.some.inj (hp''_par.symm.trans hrpar)
                subst this; omega
              · simp only [hqp, ↓reduceIte] at hget
                by_cases hpp : pCur = p
                · subst hpp
                  have hne_c : oldQFc ≠ c := fun hc ↦ hsplit_ch ⟨hqp, rfl, hc⟩
                  simp only [↓reduceIte, vector_get_set_ne _ _ hne_c] at hget
                  obtain ⟨_, _, _, hrfc⟩ := hwf.child_spec pCur hp_lt0 c r hget
                  exact ⟨hget, fun heq ↦ by subst heq; exact hne_c hrfc⟩
                · simp only [hpp, ↓reduceIte] at hget
                  obtain ⟨_, _, hrpar, _⟩ := hwf.child_spec p hp_lt0 c r hget
                  exact ⟨hget, fun heq ↦ by
                    subst heq; exact hpp (Option.some.inj (hq_par.symm.trans hrpar))⟩
            obtain ⟨hr0, hr_lt, hrpar, hrfc⟩ := hwf.child_spec p hp_lt0 c r hget0.1
            refine ⟨hr0, by rw [hsz2]; omega, ?_, ?_⟩
            · rw [hnd2_lt hr_lt]; simp only [hget0.2, ↓reduceIte]; split_ifs <;> exact hrpar
            · rw [hnd2_lt hr_lt]; simp only [hget0.2, ↓reduceIte]; split_ifs <;> exact hrfc
        · by_cases hp_au : p = st.nodes.size
          · subst hp_au
            rw [hnd2_au] at hget; dsimp only [au1, au0] at hget
            by_cases hcnl : nlFc = c
            · subst hcnl; rw [vector_get_set_same] at hget
              injection hget with hreq; subst hreq
              exact ⟨by omega, by rw [hsz2]; omega, by rw [hnd2_nl]; rfl, by rw [hnd2_nl]; rfl⟩
            · rw [vector_get_set_ne _ _ hcnl] at hget
              by_cases hcq : qNewFc = c
              · subst hcq; rw [vector_get_set_same] at hget
                injection hget with hreq; subst hreq
                exact ⟨hq0, by rw [hsz2]; omega,
                  by rw [hnd2_lt hq]; simp, by rw [hnd2_lt hq]; simp⟩
              · rw [vector_get_set_ne _ _ hcq, mkTruncNode_children, vector_get_replicate] at hget
                cases hget
          · have hp_nl : p = st.nodes.size + 1 := by rw [hsz2] at hp0; omega
            subst hp_nl; rw [hnd2_nl] at hget
            simp only [nl, mkTruncNode_children] at hget
            rw [vector_get_replicate] at hget; cases hget)
      (by rw [hnd2_nl]; rfl) hkm.1 hkm.2
  refine ⟨wfTruncState_cacheHardLink hwfB huS (by dsimp only; rw [hsz2]; omega)
    (by dsimp only; rw [hsz2]; omega)
    (fun nd ↦ decide ((st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth < k) ||
      (nd.depth + 1 == k)) a
    (fun hcond ↦ by
      dsimp only at hcond ⊢
      rw [(hdp_lt huS).1] at hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨hd_le, hts⟩ := huS_exact hcond
      refine ⟨by rw [(hdp_lt huS).1]; exact hd_le, ?_⟩
      rw [hnd2_nl, (hdp_lt huS).2.1, (hdp_lt huS).1,
        truncLabel_push_of_le st.chars a (hwf.pos_le uStart huS)]
      dsimp only [nl]
      rw [mkTruncNode_pos, mkTruncNode_depth, hnewStr_cons, hts]),
    rfl, ?_⟩
  rw [ascendWeiner_splitLeaf]
  dsimp only
  rw [Array.pop_push]
  let cached := cacheHardLink nodes2 st.nodes.size (some uStart)
    (fun nd ↦ decide ((st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth < k) ||
      (nd.depth + 1 == k)) a (st.nodes.size + 1)
  have hundo := undo_cacheHardLink nodes2 st.nodes.size uStart huS (by rw [hsz2]; omega)
    (fun nd ↦ decide ((st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth < k) ||
      (nd.depth + 1 == k)) a (st.nodes.size + 1) cached.1.pop.pop
    (by simp [cached, hsz2]) (fun _ _ ↦ by rw [Array.getElem_pop, Array.getElem_pop])
  cases st with
  | mk chars nodes lastLeaf kmersCount =>
    simp only [TruncSuffixState.mk.injEq, true_and, and_true]
    exact splitLeaf_undo_eq _ nodes2 nodes pCur q oldQFc qNewFc
      (by rw [hsz2]; dsimp only; omega) hundo.1 (fun i hi ↦ hundo.2 i hi)
      (fun i hi ↦ hnd2_lt hi) hq hne_pq hq_par rfl hp hq_ch

/-- Descending along `a : Fin σ` preserves `WFTruncState k` (`1 ≤ k`), appends `a` to `chars`,
and is inverted exactly (`O(1)` rollback) by `ascendWeiner`. -/
theorem descend_ascend_wf_spec {σ k : ℕ} (hk : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) :
    let res := descendWeiner k st a
    WFTruncState k res.1 ∧ res.1.chars = st.chars.push a ∧
      (ascendWeiner res.1 res.2.1).1 = st := by
  have hsz_push : (st.chars.push a).size = st.chars.size + 1 := Array.size_push a
  have hnewStr_cons :
      truncLabel (st.chars.push a) (st.chars.push a).size (min ((st.chars.push a).size + 1) k) =
        a.castSucc :: truncLabel st.chars st.chars.size
          (min ((st.chars.size + 1) + 1) k - 1) := by
    have hD : min ((st.chars.push a).size + 1) k =
        (min ((st.chars.size + 1) + 1) k - 1) + 1 := by omega
    rw [hD, hsz_push, truncLabel_push_succ]
  obtain ⟨uStart, huS, hstartOpt, huS_lt_k, huS_pref, huS_exact⟩ := startOpt_spec hk hwf
  have hget_ll : st.nodes[st.lastLeaf]? = some (st.nodes[st.lastLeaf]'hwf.lastLeaf_lt) :=
    Array.getElem?_eq_getElem hwf.lastLeaf_lt
  obtain ⟨pStart, hpS, hpS_eq, hpS_pref⟩ :=
    walkUpHardLink_spec hwf a (truncLabel st.chars st.chars.size
      (min ((st.chars.size + 1) + 1) k - 1)) k huS huS_lt_k huS_pref
  dsimp only
  rw [descendWeiner_def]
  dsimp only
  rw [hget_ll]; dsimp only; rw [hstartOpt]
  rcases hw : walkUpHardLink st.nodes a (some uStart) k with ⟨pStart0, s1⟩
  have hpS0_eq : pStart0 = pStart := by rw [hpS_eq, hw]
  subst pStart0; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpS h]
  have hpS_pref' : truncLabel st.chars (st.nodes[pStart]'hpS).pos (st.nodes[pStart]'hpS).depth =
      (truncLabel (st.chars.push a) (st.chars.push a).size
        (min ((st.chars.push a).size + 1) k)).take (st.nodes[pStart]'hpS).depth := by
    rw [hnewStr_cons, hpS_pref]
  have hm_post : MatchPost st k a
      (matchDown (st.chars.push a) st.nodes (st.chars.push a).size
        (min ((st.chars.push a).size + 1) k) pStart none (2 * k + 1)).1 :=
    (matchDown_spec_aux hwf a (2 * k + 1)).1 pStart hpS hpS_pref' (by omega)
  rcases hm : matchDown (st.chars.push a) st.nodes (st.chars.push a).size
      (min ((st.chars.push a).size + 1) k) pStart none (2 * k + 1) with ⟨outcome, s2⟩
  rw [hm] at hm_post
  dsimp only at hm_post ⊢
  cases outcome with
  | hitLeaf z =>
    exact descend_ascend_hitLeaf hk hwf a huS hnewStr_cons huS_exact hm_post
  | attach pCur =>
    have ⟨hp, _, _, _⟩ := hm_post
    have hget_p : st.nodes[pCur]? = some (st.nodes[pCur]'hp) := Array.getElem?_eq_getElem hp
    dsimp only; rw [hget_p]; dsimp only
    exact descend_ascend_attach hk hwf a huS hnewStr_cons huS_exact hm_post
  | splitEdge pCur q dSplit =>
    have ⟨hp, hq, _, hne_pq, _, _, _, _, _, _⟩ := hm_post
    have hcond_pq : (decide (pCur < st.nodes.size) && decide (q < st.nodes.size) &&
        (pCur != q)) = true := by simp [hp, hq, hne_pq]
    have hget_q : st.nodes[q]? = some (st.nodes[q]'hq) := Array.getElem?_eq_getElem hq
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_pq h, hget_q]; dsimp only
    exact descend_ascend_splitEdge hk hwf a huS hnewStr_cons huS_exact hm_post

/-- `descendWeiner k st a` preserves `WFTruncState k`. -/
theorem descendWeiner_wf {σ k : ℕ} (hk : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) :
    WFTruncState k (descendWeiner k st a).1 :=
  (descend_ascend_wf_spec hk hwf a).1

/-- `ascendWeiner` exactly inverts `descendWeiner` on any well-formed state (`1 ≤ k`). -/
theorem ascendWeiner_descendWeiner {σ k : ℕ} (hk : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) :
    (ascendWeiner (descendWeiner k st a).1 (descendWeiner k st a).2.1).1 = st :=
  (descend_ascend_wf_spec hk hwf a).2.2

end DescentAndRollback

end Papers.arxiv_2410_16968
