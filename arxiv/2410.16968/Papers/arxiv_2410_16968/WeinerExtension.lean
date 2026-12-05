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

public import Papers.arxiv_2410_16968.WeinerMatch

import Mathlib.Tactic.Linarith

/-!
# Suffix-Tree Extension, Hard-Link Caching, and `hitLeaf`/`attach` Descent Branches

Formalizes hard-link cache maintenance and rollback (`cacheHardLink_spec`, `undo_cacheHardLink`),
generic extension preservation of `WFTruncState` (`wfTruncState_of_extension`,
`wfTruncState_cacheHardLink`), starting-ancestor selection (`startOpt_spec`), and the `hitLeaf` and
`attach` branches of `descendWeiner` / `ascendWeiner` for Theorem `\label{t:compute_rand}` of Shay
Golan and Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v1`,
`CC BY 4.0`), under standard Lean axioms.

## Main declarations

- **Hard-link caching and rollback**: `cacheHardLink_spec`, `cacheHardLink_core_fields`,
  `undo_cacheHardLink`.
- **Invariant extension & starting node**: `wfTruncState_of_extension`,
  `wfTruncState_cacheHardLink`, `startOpt_spec`.
- **Descent/rollback branch lemmas**: `descend_ascend_hitLeaf`, `descend_ascend_attach`.

## Source correspondence

Corresponds to the suffix-tree extension, hard-link caching, and constant-time undo steps in the
proof of Theorem `\label{t:compute_rand}` (Section 2, lines 199–235) of
`arxiv.tex` (`arXiv:2410.16968v1`).

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2410_16968

section ExtensionAndCache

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

/-- Case characterization of `cacheHardLink` on a valid index `uIdx < oldNC`. -/
theorem cacheHardLink_spec {σ : ℕ} (nodes : Array (TruncNode σ)) (oldNC uIdx : ℕ)
    (hu : uIdx < oldNC) (hle : oldNC ≤ nodes.size) (cond : TruncNode σ → Bool)
    (a : Fin σ) (target : ℕ) :
    let res := cacheHardLink nodes oldNC (some uIdx) cond a target
    (res.2 = none ∧ res.1 = nodes) ∨
      (res.2 = some uIdx ∧ cond (nodes[uIdx]'(by omega)) = true ∧
        (nodes[uIdx]'(by omega)).hardLink.get a = none ∧
        res.1 = setNodeHardLink nodes uIdx a (some target)) := by
  have hget : nodes[uIdx]? = some (nodes[uIdx]'(by omega)) :=
    Array.getElem?_eq_getElem (by omega)
  dsimp only
  rw [cacheHardLink_some]
  simp only [hu, ↓reduceIte, hget]
  by_cases hc : (cond (nodes[uIdx]'(by omega)) &&
      ((nodes[uIdx]'(by omega)).hardLink.get a == none)) = true
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact Or.inr ⟨rfl, hc.1, hc.2, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    exact Or.inl ⟨rfl, rfl⟩

private lemma cacheHardLink_core_fields {σ : ℕ} (nodes : Array (TruncNode σ)) (oldNC uIdx : ℕ)
    (hu : uIdx < oldNC) (hle : oldNC ≤ nodes.size) (cond : TruncNode σ → Bool)
    (a : Fin σ) (target : ℕ) {i : ℕ} (hi : i < nodes.size) :
    let nd' := (cacheHardLink nodes oldNC (some uIdx) cond a target).1[i]'(by simp [hi])
    let nd := nodes[i]'hi
    nd'.depth = nd.depth ∧ nd'.pos = nd.pos ∧ nd'.parent = nd.parent ∧
      nd'.firstChar = nd.firstChar ∧ nd'.children = nd.children := by
  rcases cacheHardLink_spec nodes oldNC uIdx hu hle cond a target with ⟨_, heq⟩ | ⟨_, _, _, heq⟩
  · simp [heq]
  · simp only [heq, getElem_setNodeHardLink]
    split_ifs <;> simp

/-- Exact rollback of a `cacheHardLink` update given an array trimmed back to `oldNC`. -/
theorem undo_cacheHardLink {σ : ℕ} (nodesBase : Array (TruncNode σ)) (oldNC uIdx : ℕ)
    (hu : uIdx < oldNC) (hle : oldNC ≤ nodesBase.size) (cond : TruncNode σ → Bool)
    (a : Fin σ) (target : ℕ) (arr : Array (TruncNode σ)) (hsz : arr.size = oldNC)
    (harr : ∀ (i : ℕ) (hi : i < oldNC),
      arr[i]'(by omega) =
        (cacheHardLink nodesBase oldNC (some uIdx) cond a target).1[i]'(by simp; omega)) :
    let hlSet := (cacheHardLink nodesBase oldNC (some uIdx) cond a target).2
    let out := match hlSet with
      | some idx => setNodeHardLink arr idx a none
      | none => arr
    out.size = oldNC ∧ ∀ (i : ℕ) (hi : i < oldNC),
      out[i]'(by dsimp only [out, hlSet]; cases (cacheHardLink _ _ _ _ _ _).2 <;> simp [hsz, hi]) =
        nodesBase[i]'(by omega) := by
  rcases cacheHardLink_spec nodesBase oldNC uIdx hu hle cond a target with
    ⟨hhl, hnd⟩ | ⟨hhl, _, hnone, hnd⟩
  · dsimp only
    simp only [hhl]
    refine ⟨hsz, fun i hi ↦ ?_⟩
    exact (harr i hi).trans (by simp [hnd])
  · dsimp only
    simp only [hhl]
    refine ⟨by simp [hsz], fun i hi ↦ ?_⟩
    rw [getElem_setNodeHardLink]
    by_cases hui : uIdx = i
    · subst hui
      simp only [↓reduceIte, harr uIdx hi]
      have h1 : (cacheHardLink nodesBase oldNC (some uIdx) cond a target).1[uIdx]'(by
          simp; omega) =
          (setNodeHardLink nodesBase uIdx a (some target))[uIdx]'(by simp; omega) := by
        simp [hnd]
      rw [h1, getElem_setNodeHardLink]
      simp only [↓reduceIte]
      rcases hbase : nodesBase[uIdx]'(by omega) with ⟨d, pos, par, fc, ch, hl⟩
      simp only [TruncNode.mk.injEq, true_and]
      apply vector_ext_get; intro b
      by_cases hab : a = b
      · subst hab; rw [vector_get_set_same]
        have : hl.get a = none := by simpa [hbase] using hnone
        exact this.symm
      · rw [vector_get_set_ne _ _ hab, vector_get_set_ne _ _ hab]
    · simp only [hui, ↓reduceIte, harr i hi]
      have h1 : (cacheHardLink nodesBase oldNC (some uIdx) cond a target).1[i]'(by
          simp; omega) =
          (setNodeHardLink nodesBase uIdx a (some target))[i]'(by simp; omega) := by
        simp [hnd]
      rw [h1, getElem_setNodeHardLink]; simp [hui]

private lemma setNodeChild_undo_eq {σ : ℕ} (X nodes1 nodes : Array (TruncNode σ))
    (pCur : ℕ) (nlFc : Fin (σ + 1)) (hsz1 : nodes.size < nodes1.size)
    (hXsz : X.size = nodes.size)
    (hXget : ∀ i (hi : i < nodes.size), X[i]'(by omega) = nodes1[i]'(lt_trans hi hsz1))
    (h1get : ∀ i (hi : i < nodes.size), nodes1[i]'(lt_trans hi hsz1) =
      if pCur = i then
        { nodes[i]'hi with children := (nodes[i]'hi).children.set nlFc (some nodes.size) }
      else nodes[i]'hi)
    (hp : pCur < nodes.size)
    (hp_none : (nodes[pCur]'hp).children.get nlFc = none) :
    setNodeChild X pCur nlFc none = nodes := by
  apply Array.ext (by simp [hXsz])
  intro i hi1 hi2
  rw [getElem_setNodeChild, hXget i hi2, h1get i hi2]
  by_cases hpi : pCur = i
  · subst hpi
    simp only [↓reduceIte]
    rcases hnd : nodes[pCur]'hi2 with ⟨d, pos, par, fc, ch, hl⟩
    simp only [TruncNode.mk.injEq, true_and, and_true]
    apply vector_ext_get; intro c
    by_cases hcfc : nlFc = c
    · subst hcfc; rw [vector_get_set_same]
      have : ch.get nlFc = none := by simpa [hnd] using hp_none
      exact this.symm
    · rw [vector_get_set_ne _ _ hcfc, vector_get_set_ne _ _ hcfc]
  · simp [hpi]

/-- General preservation of `WFTruncState k` when extending `st.chars` by `a` and updating `nodes`,
`lastLeaf`, and `kmersCount`. -/
theorem wfTruncState_of_extension {σ k : ℕ} {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) (nodesB : Array (TruncNode σ)) (llB kmB : ℕ)
    (hle : st.nodes.size ≤ nodesB.size) (hll : llB < nodesB.size)
    (hroot_par : (nodesB[0]'(by have := hwf.size_ge; omega)).parent = none)
    (hold_preserve : ∀ {u : ℕ} (hu : u < st.nodes.size),
      let ndB := nodesB[u]'(lt_of_lt_of_le hu hle)
      let nd0 := st.nodes[u]'hu
      ndB.depth = nd0.depth ∧ ndB.pos = nd0.pos ∧ ndB.hardLink = nd0.hardLink)
    (hnew_preserve : ∀ {u : ℕ} (hu : u < nodesB.size), st.nodes.size ≤ u →
      (nodesB[u]'hu).pos ≤ (st.chars.push a).size ∧
        (nodesB[u]'hu).hardLink = Vector.replicate σ none)
    (hnonroot : ∀ (u : ℕ) (hu : u < nodesB.size), 0 < u →
      let uNd := nodesB[u]'hu
      0 < uNd.depth ∧ uNd.depth ≤ min (uNd.pos + 1) k ∧
        ∃ (p : ℕ) (hp : p < nodesB.size),
          let pNd := nodesB[p]'hp
          uNd.parent = some p ∧ pNd.depth < uNd.depth ∧
          truncLabel (st.chars.push a) pNd.pos pNd.depth =
            (truncLabel (st.chars.push a) uNd.pos uNd.depth).take pNd.depth ∧
          uNd.firstChar = suffixCharAt (st.chars.push a) uNd.pos pNd.depth ∧
          pNd.children.get uNd.firstChar = some u)
    (hchild : ∀ (p : ℕ) (hp : p < nodesB.size) (c : Fin (σ + 1)) (q : ℕ),
      (nodesB[p]'hp).children.get c = some q →
        0 < q ∧ ∃ (hq : q < nodesB.size),
          (nodesB[q]'hq).parent = some p ∧ (nodesB[q]'hq).firstChar = c)
    (hll_lbl : truncLabel (st.chars.push a) (nodesB[llB]'hll).pos (nodesB[llB]'hll).depth =
      truncLabel (st.chars.push a) (st.chars.push a).size
        (min ((st.chars.push a).size + 1) k))
    (hkm_lt : (st.chars.push a).size < k → kmB = 0)
    (hkm_ge : ∀ (hkm : k ≤ (st.chars.push a).size),
      kmB = distinctKMers k ⟨(st.chars.push a).toList, Array.length_toList⟩
        (by simpa using hkm)) :
    WFTruncState k ({
      chars := st.chars.push a, nodes := nodesB,
      lastLeaf := llB, kmersCount := kmB } : TruncSuffixState σ) where
  size_ge := le_trans hwf.size_ge hle
  lastLeaf_lt := hll
  root_spec := by
    dsimp only
    have h0 : 0 < st.nodes.size := by have := hwf.size_ge; omega
    exact ⟨(hold_preserve h0).1.trans hwf.root_spec.1, hroot_par⟩
  pos_le u hu := by
    dsimp only at hu ⊢
    by_cases hu0 : u < st.nodes.size
    · rw [(hold_preserve hu0).2.1]
      have := hwf.pos_le u hu0; simp; omega
    · exact (hnew_preserve hu (by omega)).1
  nonroot_spec := hnonroot
  child_spec := hchild
  suffix_complete j hj := by
    dsimp only at hj ⊢
    by_cases hjm : j ≤ st.chars.size
    · obtain ⟨w, hw_lt, hw_lbl⟩ := hwf.suffix_complete j hjm
      refine ⟨w, lt_of_lt_of_le hw_lt hle, ?_⟩
      rw [(hold_preserve hw_lt).2.1, (hold_preserve hw_lt).1,
        truncLabel_push_of_le st.chars a (hwf.pos_le w hw_lt),
        truncLabel_push_of_le st.chars a hjm]
      exact hw_lbl
    · have hjeq : j = (st.chars.push a).size := by
        simp only [Array.size_push] at hj ⊢; omega
      subst hjeq
      exact ⟨llB, hll, hll_lbl⟩
  lastLeaf_spec := hll_lbl
  hardLink_spec u hu b t hget := by
    dsimp only at hu hget ⊢
    by_cases hu0 : u < st.nodes.size
    · rw [(hold_preserve hu0).2.2] at hget
      obtain ⟨ht0, hd_le, htlbl⟩ := hwf.hardLink_spec u hu0 b t hget
      refine ⟨lt_of_lt_of_le ht0 hle, by rw [(hold_preserve hu0).1]; exact hd_le, ?_⟩
      rw [(hold_preserve ht0).2.1, (hold_preserve ht0).1, (hold_preserve hu0).2.1,
        (hold_preserve hu0).1, truncLabel_push_of_le st.chars a (hwf.pos_le t ht0),
        truncLabel_push_of_le st.chars a (hwf.pos_le u hu0)]
      exact htlbl
    · rw [(hnew_preserve hu (by omega)).2, vector_get_replicate] at hget
      cases hget
  kmers_lt := hkm_lt
  kmers_ge := hkm_ge

/-- Caching a hard link preserves `WFTruncState k` whenever the target condition holds. -/
theorem wfTruncState_cacheHardLink {σ k : ℕ} {stB : TruncSuffixState σ}
    (hwfB : WFTruncState k stB) {oldNC uStart target : ℕ} (huS : uStart < oldNC)
    (hle : oldNC ≤ stB.nodes.size) (ht : target < stB.nodes.size)
    (cond : TruncNode σ → Bool) (a : Fin σ)
    (htarget : cond (stB.nodes[uStart]'(by omega)) = true →
      (stB.nodes[uStart]'(by omega)).depth + 1 ≤ k ∧
      truncLabel stB.chars (stB.nodes[target]'ht).pos (stB.nodes[target]'ht).depth =
        a.castSucc :: truncLabel stB.chars (stB.nodes[uStart]'(by omega)).pos
          (stB.nodes[uStart]'(by omega)).depth) :
    WFTruncState k { stB with
      nodes := (cacheHardLink stB.nodes oldNC (some uStart) cond a target).1 } := by
  have hcore := fun (i : ℕ) (hi : i < stB.nodes.size) ↦
    cacheHardLink_core_fields stB.nodes oldNC uStart huS hle cond a target hi
  refine
    { size_ge := by dsimp only; simp [hwfB.size_ge]
      lastLeaf_lt := by dsimp only; simp [hwfB.lastLeaf_lt]
      root_spec := by
        dsimp only
        have hc0 := hcore 0 (by have := hwfB.size_ge; omega)
        exact ⟨hc0.1.trans hwfB.root_spec.1, hc0.2.2.1.trans hwfB.root_spec.2⟩
      pos_le := fun u hu ↦ by
        dsimp only at hu ⊢
        have hu' : u < stB.nodes.size := by simpa using hu
        rw [(hcore u hu').2.1]; exact hwfB.pos_le u hu'
      nonroot_spec := fun u hu hu0 ↦ by
        dsimp only at hu ⊢
        have hu' : u < stB.nodes.size := by simpa using hu
        have hcu := hcore u hu'
        obtain ⟨hd0, hdle, p, hp, hpar, hplt, hplbl, hfc, hpch⟩ :=
          hwfB.nonroot_spec u hu' hu0
        have hcp := hcore p hp
        refine ⟨by rw [hcu.1]; exact hd0, by rw [hcu.1, hcu.2.1]; exact hdle,
          p, by simpa using hp, by rw [hcu.2.2.1]; exact hpar,
          by rw [hcp.1, hcu.1]; exact hplt,
          by rw [hcp.2.1, hcp.1, hcu.2.1, hcu.1]; exact hplbl,
          by rw [hcu.2.2.2.1, hcu.2.1, hcp.1]; exact hfc,
          by rw [hcp.2.2.2.2, hcu.2.2.2.1]; exact hpch⟩
      child_spec := fun p hp c q hget ↦ by
        dsimp only at hp hget ⊢
        have hp' : p < stB.nodes.size := by simpa using hp
        rw [(hcore p hp').2.2.2.2] at hget
        obtain ⟨hq0, hq, hqpar, hqfc⟩ := hwfB.child_spec p hp' c q hget
        have hcq := hcore q hq
        exact ⟨hq0, by simpa using hq, hcq.2.2.1.trans hqpar, hcq.2.2.2.1.trans hqfc⟩
      suffix_complete := fun j hj ↦ by
        dsimp only at hj ⊢
        obtain ⟨w, hw_lt, hw_lbl⟩ := hwfB.suffix_complete j hj
        have hcw := hcore w hw_lt
        exact ⟨w, by simpa using hw_lt, by rw [hcw.2.1, hcw.1]; exact hw_lbl⟩
      lastLeaf_spec := by
        dsimp only
        have hcl := hcore stB.lastLeaf hwfB.lastLeaf_lt
        rw [hcl.2.1, hcl.1]; exact hwfB.lastLeaf_spec
      hardLink_spec := fun u hu b t hget ↦ by
        dsimp only at hu hget ⊢
        have hu' : u < stB.nodes.size := by simpa using hu
        have hcu := hcore u hu'
        rcases cacheHardLink_spec stB.nodes oldNC uStart huS hle cond a target with
          ⟨_, hnd⟩ | ⟨_, hcond, _, hnd⟩
        · have hget0 : (stB.nodes[u]'hu').hardLink.get b = some t := by
            simpa [hnd] using hget
          obtain ⟨ht0, hd_le, htlbl⟩ := hwfB.hardLink_spec u hu' b t hget0
          have hct := hcore t ht0
          exact ⟨by simpa using ht0, by rw [hcu.1]; exact hd_le,
            by rw [hct.2.1, hct.1, hcu.2.1, hcu.1]; exact htlbl⟩
        · have hget' : ((setNodeHardLink stB.nodes uStart a (some target))[u]'(by
              simpa [hnd] using hu)).hardLink.get b = some t := by
            simpa [hnd] using hget
          rw [getElem_setNodeHardLink] at hget'
          by_cases hus : uStart = u
          · subst hus
            by_cases hab : a = b
            · subst hab
              simp only [↓reduceIte, vector_get_set_same, Option.some.injEq] at hget'
              subst hget'
              obtain ⟨hd_le, htlbl⟩ := htarget hcond
              have hct := hcore target ht
              exact ⟨by simpa using ht, by rw [hcu.1]; exact hd_le,
                by rw [hct.2.1, hct.1, hcu.2.1, hcu.1]; exact htlbl⟩
            · simp only [↓reduceIte, vector_get_set_ne _ _ hab] at hget'
              obtain ⟨ht0, hd_le, htlbl⟩ := hwfB.hardLink_spec uStart hu' b t hget'
              have hct := hcore t ht0
              exact ⟨by simpa using ht0, by rw [hcu.1]; exact hd_le,
                by rw [hct.2.1, hct.1, hcu.2.1, hcu.1]; exact htlbl⟩
          · simp only [hus, ↓reduceIte] at hget'
            obtain ⟨ht0, hd_le, htlbl⟩ := hwfB.hardLink_spec u hu' b t hget'
            have hct := hcore t ht0
            exact ⟨by simpa using ht0, by rw [hcu.1]; exact hd_le,
              by rw [hct.2.1, hct.1, hcu.2.1, hcu.1]; exact htlbl⟩
      kmers_lt := hwfB.kmers_lt
      kmers_ge := hwfB.kmers_ge }

/-- Specification of the ancestor starting node `startOpt` used by `walkUpHardLink`. -/
theorem startOpt_spec {σ k : ℕ} (hk : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) :
    let oldLL := st.lastLeaf
    let oldNd := st.nodes[oldLL]'hwf.lastLeaf_lt
    let oldDepth := oldNd.depth
    let newDepth := min ((st.chars.size + 1) + 1) k
    let targetSuffix := truncLabel st.chars st.chars.size (newDepth - 1)
    let startOpt := if oldDepth == k then oldNd.parent else some oldLL
    ∃ (uStart : ℕ) (huS : uStart < st.nodes.size),
      startOpt = some uStart ∧
      (st.nodes[uStart]'huS).depth < k ∧
      truncLabel st.chars (st.nodes[uStart]'huS).pos (st.nodes[uStart]'huS).depth =
        targetSuffix.take (st.nodes[uStart]'huS).depth ∧
      ((oldDepth < k ∨ (st.nodes[uStart]'huS).depth + 1 = k) →
        (st.nodes[uStart]'huS).depth + 1 ≤ k ∧
        truncLabel st.chars (st.nodes[uStart]'huS).pos (st.nodes[uStart]'huS).depth =
          targetSuffix) := by
  intro oldLL oldNd oldDepth newDepth targetSuffix startOpt
  have hold_d : (st.nodes[oldLL]'hwf.lastLeaf_lt).depth = min (st.chars.size + 1) k :=
    wf_lastLeaf_depth hwf
  have hold_lbl : truncLabel st.chars (st.nodes[oldLL]'hwf.lastLeaf_lt).pos
      (st.nodes[oldLL]'hwf.lastLeaf_lt).depth =
      truncLabel st.chars st.chars.size (st.nodes[oldLL]'hwf.lastLeaf_lt).depth := by
    simpa [oldLL, hold_d] using hwf.lastLeaf_spec
  by_cases hdk : oldDepth == k
  · have hdk' : (st.nodes[oldLL]'hwf.lastLeaf_lt).depth = k := beq_iff_eq.mp hdk
    have hll_pos : 0 < oldLL := by
      by_contra h0
      have h0' : oldLL = 0 := by omega
      have hd0 : (st.nodes[oldLL]'hwf.lastLeaf_lt).depth = 0 := by simp [h0', hwf.root_spec.1]
      omega
    obtain ⟨p₀, hp₀, hp₀_par, hp₀_lt, hp₀_lbl, _, _⟩ :=
      (hwf.nonroot_spec oldLL hwf.lastLeaf_lt hll_pos).2.2
    have hnd_eq : newDepth = k := by simp only [newDepth]; omega
    have hp₀_lt_k : (st.nodes[p₀]'hp₀).depth < k := by omega
    refine ⟨p₀, hp₀, by
        dsimp only [startOpt]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdk h)]
        exact hp₀_par,
      hp₀_lt_k, ?_, ?_⟩
    · rw [hp₀_lbl, hold_lbl, take_truncLabel_of_le _ _ hp₀_lt.le]
      simp only [targetSuffix, hnd_eq]
      rw [take_truncLabel_of_le _ _ (by omega)]
    · intro hcond
      have hd_p0 : (st.nodes[p₀]'hp₀).depth = k - 1 := by
        rcases hcond with h1 | h1
        · dsimp only [oldDepth, oldNd] at h1; omega
        · omega
      refine ⟨by omega, ?_⟩
      rw [hp₀_lbl, hold_lbl, take_truncLabel_of_le _ _ hp₀_lt.le, hd_p0]
      simp [targetSuffix, hnd_eq]
  · have hne : oldDepth ≠ k := by simpa [beq_iff_eq] using hdk
    have hlt_k : (st.nodes[oldLL]'hwf.lastLeaf_lt).depth < k := by
      dsimp only [oldDepth, oldNd] at hne; omega
    have hold_eq : (st.nodes[oldLL]'hwf.lastLeaf_lt).depth = st.chars.size + 1 := by omega
    have hnd_eq : newDepth - 1 = (st.nodes[oldLL]'hwf.lastLeaf_lt).depth := by
      simp only [newDepth]; omega
    refine ⟨oldLL, hwf.lastLeaf_lt, by simp [startOpt, hdk], hlt_k, ?_,
      fun _ ↦ ⟨by omega, ?_⟩⟩
    · simp only [targetSuffix, hnd_eq]
      rw [hold_lbl, List.take_of_length_le (by simp)]
    · simp only [targetSuffix, hnd_eq]; exact hold_lbl

/-- Preservation of `WFTruncState k` and exact rollback in the `hitLeaf` branch of `descendWeiner`.
-/
theorem descend_ascend_hitLeaf {σ k : ℕ} (hk : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) {uStart z : ℕ} (huS : uStart < st.nodes.size)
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
    (hm_post : MatchPost st k a (.hitLeaf z)) :
    let cached := cacheHardLink st.nodes st.nodes.size (some uStart)
      (fun nd ↦ nd.depth + 1 == k) a z
    let resSt : TruncSuffixState σ :=
      { chars := st.chars.push a, nodes := cached.1, lastLeaf := z, kmersCount := st.kmersCount }
    WFTruncState k resSt ∧ resSt.chars = st.chars.push a ∧
      (ascendWeiner resSt (.hitLeaf st.lastLeaf st.kmersCount a cached.2)).1 = st := by
  dsimp only
  obtain ⟨hz, hzd, hzlbl⟩ := hm_post
  have hkm := kmers_of_hitLeaf hk hwf a hz hzd hzlbl
  let stB : TruncSuffixState σ :=
    { chars := st.chars.push a, nodes := st.nodes, lastLeaf := z, kmersCount := st.kmersCount }
  have hwfB : WFTruncState k stB :=
    wfTruncState_of_extension hwf a st.nodes z st.kmersCount le_rfl hz hwf.root_spec.2
      (fun _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ hge ↦ by omega)
      (fun u hu hu0 ↦ by
        obtain ⟨hd0, hdle, p, hp, hpar, hplt, hplbl, hfc, hpch⟩ := hwf.nonroot_spec u hu hu0
        refine ⟨hd0, hdle, p, hp, hpar, hplt, ?_, ?_, hpch⟩
        · rwa [truncLabel_push_of_le st.chars a (hwf.pos_le p hp),
            truncLabel_push_of_le st.chars a (hwf.pos_le u hu)]
        · rwa [suffixCharAt_push_of_le st.chars a (hwf.pos_le u hu)])
      hwf.child_spec
      (by rw [truncLabel_push_of_le st.chars a (hwf.pos_le z hz)]; exact hzlbl)
      hkm.1 hkm.2
  refine ⟨wfTruncState_cacheHardLink hwfB huS le_rfl hz (fun nd ↦ nd.depth + 1 == k) a
    (fun hcond ↦ by
      obtain ⟨hd_le, hts⟩ := huS_exact (Or.inr (beq_iff_eq.mp hcond))
      refine ⟨hd_le, ?_⟩
      rw [truncLabel_push_of_le st.chars a (hwf.pos_le z hz),
        truncLabel_push_of_le st.chars a (hwf.pos_le uStart huS), hzlbl, hnewStr_cons, hts]),
    rfl, ?_⟩
  rw [ascendWeiner_hitLeaf]
  dsimp only
  rw [Array.pop_push]
  have hundo := undo_cacheHardLink st.nodes st.nodes.size uStart huS le_rfl
    (fun nd ↦ nd.depth + 1 == k) a z
    (cacheHardLink st.nodes st.nodes.size (some uStart) (fun nd ↦ nd.depth + 1 == k) a z).1
    (by simp) (fun _ _ ↦ rfl)
  cases st with
  | mk chars nodes lastLeaf kmersCount =>
    simp only [TruncSuffixState.mk.injEq, true_and, and_true]
    exact Array.ext hundo.1 fun i hi1 _ ↦ hundo.2 i (by omega)

/-- Preservation of `WFTruncState k` and exact rollback in the `attach` branch of `descendWeiner`.
-/
theorem descend_ascend_attach {σ k : ℕ} (hk : 1 ≤ k) {st : TruncSuffixState σ}
    (hwf : WFTruncState k st) (a : Fin σ) {uStart pCur : ℕ} (huS : uStart < st.nodes.size)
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
    (hm_post : MatchPost st k a (.attach pCur)) :
    let chars := st.chars.push a
    let newPos := chars.size
    let newDepth := min (newPos + 1) k
    let oldDepth := (st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth
    let newKmers := if oldDepth == k then st.kmersCount + 1 else st.kmersCount
    let nlFc := suffixCharAt chars newPos (st.nodes[pCur]'hm_post.1).depth
    let nl := mkTruncNode σ newDepth newPos (some pCur) nlFc
    let nodes1 := setNodeChild (st.nodes.push nl) pCur nlFc (some st.nodes.size)
    let cached := cacheHardLink nodes1 st.nodes.size (some uStart)
      (fun nd ↦ decide (oldDepth < k) || (nd.depth + 1 == k)) a st.nodes.size
    let resSt : TruncSuffixState σ :=
      { chars := chars, nodes := cached.1, lastLeaf := st.nodes.size, kmersCount := newKmers }
    WFTruncState k resSt ∧ resSt.chars = chars ∧
      (ascendWeiner resSt
        (.attachLeaf st.lastLeaf st.kmersCount st.nodes.size a pCur nlFc cached.2)).1 = st := by
  dsimp only
  obtain ⟨hp, hp_lt, hp_lbl, hp_none⟩ := hm_post
  have hnd_pos : 1 ≤ min ((st.chars.push a).size + 1) k := by omega
  have hkm := kmers_of_newLeaf hk hwf a
    (not_exists_node_eq_newStr_of_attach hwf a ⟨hp, hp_lt, hp_lbl, hp_none⟩)
  let nlFc := suffixCharAt (st.chars.push a) (st.chars.push a).size (st.nodes[pCur]'hp).depth
  let nl := mkTruncNode σ (min ((st.chars.push a).size + 1) k) (st.chars.push a).size
    (some pCur) nlFc
  let nodes1 := setNodeChild (st.nodes.push nl) pCur nlFc (some st.nodes.size)
  have hsz1 : nodes1.size = st.nodes.size + 1 := by simp [nodes1]
  have hnd1_lt : ∀ {u : ℕ} (hu : u < st.nodes.size),
      nodes1[u]'(by rw [hsz1]; omega) =
        if pCur = u then
          { st.nodes[u]'hu with
            children := ((st.nodes[u]'hu).children.set nlFc (some st.nodes.size)) }
        else st.nodes[u]'hu := by
    intro u hu
    simp only [nodes1, getElem_setNodeChild]
    rw [Array.getElem_push_lt hu]
  have hnd1_nl : nodes1[st.nodes.size]'(by rw [hsz1]; omega) = nl := by
    simp only [nodes1, getElem_setNodeChild, hp.ne, ↓reduceIte, Array.getElem_push_eq]
  let nk := if (st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth == k then
      st.kmersCount + 1 else st.kmersCount
  have hwfB : WFTruncState k ({
      chars := st.chars.push a, nodes := nodes1,
      lastLeaf := st.nodes.size, kmersCount := nk } : TruncSuffixState σ) :=
    wfTruncState_of_extension hwf a nodes1 st.nodes.size nk
      (by rw [hsz1]; omega) (by rw [hsz1]; omega)
      (by rw [hnd1_lt (by have := hwf.size_ge; omega)]; split_ifs <;> exact hwf.root_spec.2)
      (fun hu ↦ by rw [hnd1_lt hu]; split_ifs <;> simp)
      (fun {u} hu hge ↦ by
        have heq : u = st.nodes.size := by rw [hsz1] at hu; omega
        subst heq; rw [hnd1_nl]; exact ⟨by simp [nl], rfl⟩)
      (fun u hu hu0 ↦ by
        by_cases hu_lt : u < st.nodes.size
        · obtain ⟨hd0, hdle, p, hp0, hpar, hplt, hplbl, hfc, hpch⟩ :=
            hwf.nonroot_spec u hu_lt hu0
          have hnu : (nodes1[u]'hu).depth = (st.nodes[u]'hu_lt).depth ∧
              (nodes1[u]'hu).pos = (st.nodes[u]'hu_lt).pos ∧
              (nodes1[u]'hu).parent = (st.nodes[u]'hu_lt).parent ∧
              (nodes1[u]'hu).firstChar = (st.nodes[u]'hu_lt).firstChar := by
            rw [hnd1_lt hu_lt]; split_ifs <;> simp
          have hp1 : p < nodes1.size := by rw [hsz1]; omega
          have hnp : (nodes1[p]'hp1).depth = (st.nodes[p]'hp0).depth ∧
              (nodes1[p]'hp1).pos = (st.nodes[p]'hp0).pos := by
            rw [hnd1_lt hp0]; split_ifs <;> simp
          refine ⟨by rw [hnu.1]; exact hd0, by rw [hnu.1, hnu.2.1]; exact hdle,
            p, hp1, by rw [hnu.2.2.1]; exact hpar, by rw [hnp.1, hnu.1]; exact hplt, ?_, ?_, ?_⟩
          · rw [hnp.2, hnp.1, hnu.2.1, hnu.1,
              truncLabel_push_of_le st.chars a (hwf.pos_le p hp0),
              truncLabel_push_of_le st.chars a (hwf.pos_le u hu_lt)]
            exact hplbl
          · rw [hnu.2.2.2, hnu.2.1, hnp.1,
              suffixCharAt_push_of_le st.chars a (hwf.pos_le u hu_lt)]
            exact hfc
          · rw [hnu.2.2.2, hnd1_lt hp0]
            split_ifs with hpeq
            · subst hpeq
              have hne_fc : nlFc ≠ (st.nodes[u]'hu_lt).firstChar := by
                intro heq; rw [← heq, hp_none] at hpch; cases hpch
              rw [vector_get_set_ne _ _ hne_fc]; exact hpch
            · exact hpch
        · have hueq : u = st.nodes.size := by rw [hsz1] at hu; omega
          subst hueq
          have hp1 : pCur < nodes1.size := by rw [hsz1]; omega
          have hnp : (nodes1[pCur]'hp1).depth = (st.nodes[pCur]'hp).depth ∧
              (nodes1[pCur]'hp1).pos = (st.nodes[pCur]'hp).pos := by
            rw [hnd1_lt hp]; simp
          refine ⟨by rw [hnd1_nl]; exact hnd_pos,
            by rw [hnd1_nl]; simp [nl],
            pCur, hp1, by rw [hnd1_nl]; rfl,
            by rw [hnp.1, hnd1_nl]; exact hp_lt, ?_, ?_, ?_⟩
          · rw [hnp.2, hnp.1, hnd1_nl, truncLabel_push_of_le st.chars a (hwf.pos_le pCur hp)]
            exact hp_lbl
          · rw [hnd1_nl, hnp.1]; rfl
          · rw [hnd1_nl, hnd1_lt hp]; simp [nl, vector_get_set_same])
      (fun p hp0 c q hget ↦ by
        by_cases hp_lt0 : p < st.nodes.size
        · rw [hnd1_lt hp_lt0] at hget
          by_cases hnew : pCur = p ∧ nlFc = c
          · rcases hnew with ⟨rfl, rfl⟩
            simp only [↓reduceIte, vector_get_set_same, Option.some.injEq] at hget
            subst hget
            exact ⟨by have := hwf.size_ge; omega, by rw [hsz1]; omega,
              by rw [hnd1_nl]; rfl, by rw [hnd1_nl]; rfl⟩
          · have hget0 : (st.nodes[p]'hp_lt0).children.get c = some q := by
              by_cases hpeq : pCur = p
              · subst hpeq
                have hne_c : nlFc ≠ c := fun h ↦ hnew ⟨rfl, h⟩
                simpa [vector_get_set_ne _ _ hne_c] using hget
              · simpa [hpeq] using hget
            obtain ⟨hq0, hq_lt, hqpar, hqfc⟩ := hwf.child_spec p hp_lt0 c q hget0
            refine ⟨hq0, by rw [hsz1]; omega, ?_, ?_⟩
            · rw [hnd1_lt hq_lt]; split_ifs <;> exact hqpar
            · rw [hnd1_lt hq_lt]; split_ifs <;> exact hqfc
        · have hpeq : p = st.nodes.size := by rw [hsz1] at hp0; omega
          subst hpeq; rw [hnd1_nl] at hget
          simp only [nl, mkTruncNode_children] at hget
          rw [vector_get_replicate] at hget; cases hget)
      (by rw [hnd1_nl]; rfl) hkm.1 hkm.2
  refine ⟨wfTruncState_cacheHardLink hwfB huS (by dsimp only; rw [hsz1]; omega)
    (by dsimp only; rw [hsz1]; omega)
    (fun nd ↦ decide ((st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth < k) ||
      (nd.depth + 1 == k)) a
    (fun hcond ↦ by
      dsimp only at hcond ⊢
      have hnuS : (nodes1[uStart]'(by rw [hsz1]; omega)).depth =
          (st.nodes[uStart]'huS).depth ∧
          (nodes1[uStart]'(by rw [hsz1]; omega)).pos = (st.nodes[uStart]'huS).pos := by
        rw [hnd1_lt huS]; split_ifs <;> simp
      rw [hnuS.1] at hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨hd_le, hts⟩ := huS_exact hcond
      refine ⟨by rw [hnuS.1]; exact hd_le, ?_⟩
      rw [hnd1_nl, hnuS.2, hnuS.1, truncLabel_push_of_le st.chars a (hwf.pos_le uStart huS)]
      dsimp only [nl]
      rw [mkTruncNode_pos, mkTruncNode_depth, hnewStr_cons, hts]),
    rfl, ?_⟩
  rw [ascendWeiner_attachLeaf]
  dsimp only
  rw [Array.pop_push]
  let cached := cacheHardLink nodes1 st.nodes.size (some uStart)
    (fun nd ↦ decide ((st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth < k) ||
      (nd.depth + 1 == k)) a st.nodes.size
  have hundo := undo_cacheHardLink nodes1 st.nodes.size uStart huS (by rw [hsz1]; omega)
    (fun nd ↦ decide ((st.nodes[st.lastLeaf]'hwf.lastLeaf_lt).depth < k) ||
      (nd.depth + 1 == k)) a st.nodes.size cached.1.pop
    (by simp [cached, hsz1]) (fun _ _ ↦ by dsimp only [cached]; rw [Array.getElem_pop])
  cases st with
  | mk chars nodes lastLeaf kmersCount =>
    simp only [TruncSuffixState.mk.injEq, true_and, and_true]
    exact setNodeChild_undo_eq _ nodes1 nodes pCur nlFc (by rw [hsz1]; dsimp only; omega) hundo.1
      (fun i hi ↦ hundo.2 i hi) (fun i hi ↦ hnd1_lt hi) hp hp_none

end ExtensionAndCache

end Papers.arxiv_2410_16968
