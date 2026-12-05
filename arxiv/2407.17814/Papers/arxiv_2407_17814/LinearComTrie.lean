module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_17814.LinearTrie
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Compact Trie (`ComTrie`), Child List, and `des` Extraction

Extracts `ComTrie(S')`, immediate `comChildren`, and shallowest `ComTrie` descendants `des`
from `LinTrieState` in `3 * numNodes` elementary operations
(`main.tex:698-701`).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick

section LinearComTrie

/-- Boolean indicator of `ComTrie` membership on `LinTrieState`. -/
def isComTrieLin (st : LinTrieState) (v : ℕ) : Bool :=
  v == 0 || (st.strId.getD v none).isSome || decide (2 ≤ st.childCount.getD v 0)

/-- Assign consecutive `ComTrie` indices `0 .. numCom - 1` to all `ComTrie` nodes in `st`. -/
def assignComIdsAux (st : LinTrieState) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ × Array ℕ
  | 0, _, comOfTrie, trieOfCom => (comOfTrie, trieOfCom)
  | rem + 1, v, comOfTrie, trieOfCom =>
    if isComTrieLin st v then
      assignComIdsAux st rem (v + 1) (comOfTrie.push trieOfCom.size) (trieOfCom.push v)
    else
      assignComIdsAux st rem (v + 1) (comOfTrie.push 0) trieOfCom

/-- Build `comChildren` and nearest-`ComTrie`-ancestor table in one forward pass over `0 .. N-1`. -/
def buildComChildrenAux (st : LinTrieState) (comOfTrie : Array ℕ) :
    ℕ → ℕ → Array (List ℕ) → Array ℕ → Array (List ℕ) × Array ℕ
  | 0, _, children, ancCom => (children, ancCom)
  | rem + 1, v, children, ancCom =>
    if v = 0 then
      buildComChildrenAux st comOfTrie rem (v + 1) children (ancCom.push 0)
    else
      let pAnc := ancCom.getD (st.parent.getD v 0) 0
      if isComTrieLin st v then
        let u := comOfTrie.getD v 0
        buildComChildrenAux st comOfTrie rem (v + 1)
          (children.set! pAnc (u :: children.getD pAnc [])) (ancCom.push u)
      else
        buildComChildrenAux st comOfTrie rem (v + 1) children (ancCom.push pAnc)

/-- Compute `des` for every trie node in one reverse pass from `numNodes - 1` down to `0`. -/
def buildDesAux (st : LinTrieState) (comOfTrie : Array ℕ) :
    ℕ → Array ℕ → Array ℕ
  | 0, desArr => desArr
  | v + 1, desArr =>
    let d :=
      if isComTrieLin st v then comOfTrie.getD v 0
      else desArr.getD (st.firstChild.getD v 0) 0
    buildDesAux st comOfTrie v (desArr.set! v d)

/-- Result of linear-time `ComTrie` + `comChildren` + `des` extraction from `LinTrieState`. -/
structure LinComTrieResult where
  /-- Number of `ComTrie` nodes (`0` is the root `[]`). -/
  numCom : ℕ
  /-- Mapping from trie node id to `ComTrie` node id (valid on `isComTrieLin` nodes). -/
  comOfTrie : Array ℕ
  /-- Mapping from `ComTrie` node id to trie node id. -/
  trieOfCom : Array ℕ
  /-- Immediate `ComTrie` child lists (each `Nodup`). -/
  comChildren : Array (List ℕ)
  /-- Nearest `ComTrie` ancestor table. -/
  ancCom : Array ℕ
  /-- Shallowest `ComTrie` descendant `des(v)` for every trie node `v`. -/
  desArr : Array ℕ
  /-- Total elementary operations (`3 * st.numNodes`). -/
  cost : ℕ

/-- Extract `ComTrie`, `comChildren`, and `des` from `LinTrieState` in `3 * st.numNodes` steps. -/
def buildLinearComTrie (st : LinTrieState) : LinComTrieResult :=
  let (comOfTrie, trieOfCom) := assignComIdsAux st st.numNodes 0 #[] #[]
  let numCom := trieOfCom.size
  let (comChildren, ancCom) :=
    buildComChildrenAux st comOfTrie st.numNodes 0 (Array.replicate numCom []) #[]
  let desArr := buildDesAux st comOfTrie st.numNodes (Array.replicate st.numNodes 0)
  { numCom, comOfTrie, trieOfCom, comChildren, ancCom, desArr, cost := 3 * st.numNodes }

/-- Exact operation count of `buildLinearComTrie`. -/
theorem buildLinearComTrie_cost (st : LinTrieState) :
    (buildLinearComTrie st).cost = 3 * st.numNodes := by
  rfl

private theorem assignComIdsAux_spec (st : LinTrieState) (rem v : ℕ)
    (cot toc : Array ℕ) (hcot : cot.size = v)
    (htoc_spec : ∀ u < toc.size, toc.getD u 0 < v ∧ isComTrieLin st (toc.getD u 0) = true ∧
      cot.getD (toc.getD u 0) 0 = u)
    (htoc_mono : ∀ u₁ u₂, u₁ < u₂ → u₂ < toc.size → toc.getD u₁ 0 < toc.getD u₂ 0)
    (hcom_spec : ∀ w < v, isComTrieLin st w = true →
      cot.getD w 0 < toc.size ∧ toc.getD (cot.getD w 0) 0 = w) :
    let (cot', toc') := assignComIdsAux st rem v cot toc
    cot'.size = v + rem ∧
    (∀ u < toc'.size, toc'.getD u 0 < v + rem ∧ isComTrieLin st (toc'.getD u 0) = true ∧
      cot'.getD (toc'.getD u 0) 0 = u) ∧
    (∀ u₁ u₂, u₁ < u₂ → u₂ < toc'.size → toc'.getD u₁ 0 < toc'.getD u₂ 0) ∧
    (∀ w < v + rem, isComTrieLin st w = true →
      cot'.getD w 0 < toc'.size ∧ toc'.getD (cot'.getD w 0) 0 = w) := by
  induction rem generalizing v cot toc with
  | zero => exact ⟨hcot, htoc_spec, htoc_mono, hcom_spec⟩
  | succ rem' ih =>
    unfold assignComIdsAux
    split_ifs with hc
    · have hrec := ih (v + 1) (cot.push toc.size) (toc.push v) (by simp [hcot])
        (fun u hu => by
          by_cases huo : u < toc.size
          · rw [array_getD_push_lt toc v 0 huo]
            obtain ⟨h1, h2, h3⟩ := htoc_spec u huo
            rw [array_getD_push_lt cot toc.size 0 (by omega)]
            exact ⟨by omega, h2, h3⟩
          · have hueq : u = toc.size := by simp at hu; omega
            subst hueq
            rw [array_getD_push_eq toc v 0]
            refine ⟨by omega, hc, ?_⟩
            simpa [hcot] using array_getD_push_eq cot toc.size 0)
        (fun u₁ u₂ h12 h2 => by
          by_cases h2o : u₂ < toc.size
          · rw [array_getD_push_lt toc v 0 (by omega), array_getD_push_lt toc v 0 h2o]
            exact htoc_mono u₁ u₂ h12 h2o
          · have h2eq : u₂ = toc.size := by simp at h2; omega
            subst h2eq
            rw [array_getD_push_lt toc v 0 h12, array_getD_push_eq toc v 0]
            exact (htoc_spec u₁ h12).1)
        (fun w hw hcw => by
          by_cases hwo : w < v
          · rw [array_getD_push_lt cot toc.size 0 (by omega)]
            obtain ⟨h1, h2⟩ := hcom_spec w hwo hcw
            exact ⟨by simp only [Array.size_push]; omega, (array_getD_push_lt toc v 0 h1).trans h2⟩
          · have hweq : w = v := by omega
            subst w
            have hget : (cot.push toc.size).getD v 0 = toc.size := by
              simpa [hcot] using array_getD_push_eq cot toc.size 0
            rw [hget]
            exact ⟨by simp, array_getD_push_eq toc v 0⟩)
      simpa [Nat.add_assoc, Nat.add_comm 1] using hrec
    · have hrec := ih (v + 1) (cot.push 0) toc (by simp [hcot])
        (fun u hu => by
          obtain ⟨h1, h2, h3⟩ := htoc_spec u hu
          rw [array_getD_push_lt cot 0 0 (by omega)]
          exact ⟨by omega, h2, h3⟩)
        htoc_mono
        (fun w hw hcw => by
          by_cases hwo : w < v
          · rw [array_getD_push_lt cot 0 0 (by omega)]
            exact hcom_spec w hwo hcw
          · have hweq : w = v := by omega
            subst hweq; simp [hc] at hcw)
      simpa [Nat.add_assoc, Nat.add_comm 1] using hrec

private theorem buildComChildrenAux_spec (st : LinTrieState) (cot toc : Array ℕ)
    (hpar_lt : ∀ v, 0 < v → v < st.numNodes → st.parent.getD v 0 < v)
    (htoc_spec : ∀ u < toc.size, toc.getD u 0 < st.numNodes ∧
      isComTrieLin st (toc.getD u 0) = true ∧ cot.getD (toc.getD u 0) 0 = u)
    (hcom_spec : ∀ w < st.numNodes, isComTrieLin st w = true →
      cot.getD w 0 < toc.size ∧ toc.getD (cot.getD w 0) 0 = w)
    (hroot_com : cot.getD 0 0 = 0 ∧ toc.getD 0 0 = 0 ∧ 0 < toc.size)
    (rem v : ℕ) (hlim : v + rem = st.numNodes) (ch : Array (List ℕ)) (anc : Array ℕ)
    (hch_sz : ch.size = toc.size) (hanc_sz : anc.size = v)
    (hanc_lt : ∀ w < v, anc.getD w 0 < toc.size)
    (hanc_root : 0 < v → anc.getD 0 0 = 0)
    (hanc_com : ∀ w < v, isComTrieLin st w = true → anc.getD w 0 = cot.getD w 0)
    (hanc_non : ∀ w < v, 0 < w → isComTrieLin st w = false →
      anc.getD w 0 = anc.getD (st.parent.getD w 0) 0)
    (hch_nd : ∀ u < toc.size, (ch.getD u []).Nodup)
    (hch_mem : ∀ u < toc.size, ∀ c, c ∈ ch.getD u [] ↔
      c < toc.size ∧ 0 < toc.getD c 0 ∧ toc.getD c 0 < v ∧
        anc.getD (st.parent.getD (toc.getD c 0) 0) 0 = u) :
    let (ch', anc') := buildComChildrenAux st cot rem v ch anc
    ch'.size = toc.size ∧ anc'.size = st.numNodes ∧
    (∀ w < st.numNodes, anc'.getD w 0 < toc.size) ∧
    (0 < st.numNodes → anc'.getD 0 0 = 0) ∧
    (∀ w < st.numNodes, isComTrieLin st w = true → anc'.getD w 0 = cot.getD w 0) ∧
    (∀ w < st.numNodes, 0 < w → isComTrieLin st w = false →
      anc'.getD w 0 = anc'.getD (st.parent.getD w 0) 0) ∧
    (∀ u < toc.size, (ch'.getD u []).Nodup) ∧
    (∀ u < toc.size, ∀ c, c ∈ ch'.getD u [] ↔
      c < toc.size ∧ 0 < toc.getD c 0 ∧
        anc'.getD (st.parent.getD (toc.getD c 0) 0) 0 = u) := by
  induction rem generalizing v ch anc with
  | zero =>
    have hv_eq : v = st.numNodes := by omega
    subst hv_eq
    refine ⟨hch_sz, hanc_sz, hanc_lt, hanc_root, hanc_com, hanc_non, hch_nd, fun u hu c => ?_⟩
    rw [hch_mem u hu c]
    exact ⟨fun ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩,
      fun ⟨h1, h2, h4⟩ => ⟨h1, h2, (htoc_spec c h1).1, h4⟩⟩
  | succ rem' ih =>
    unfold buildComChildrenAux
    split_ifs with hv0 hc
    · subst hv0
      have hrec := ih 1 (by omega) ch (anc.push 0) hch_sz (by simp [hanc_sz])
        (fun w hw => by
          have : w = 0 := by omega
          subst w
          rw [show (anc.push 0).getD 0 0 = 0 by simpa [hanc_sz] using array_getD_push_eq anc 0 0]
          exact hroot_com.2.2)
        (fun _ => by simpa [hanc_sz] using array_getD_push_eq anc 0 0)
        (fun w hw _ => by
          have : w = 0 := by omega
          subst this
          rw [show (anc.push 0).getD 0 0 = 0 by simpa [hanc_sz] using array_getD_push_eq anc 0 0,
            hroot_com.1])
        (fun w hw hpos _ => by omega)
        hch_nd
        (fun u hu c => by
          rw [hch_mem u hu c]
          constructor
          · rintro ⟨_, h2, h3, _⟩; omega
          · rintro ⟨_, h2, h3, _⟩; omega)
      exact hrec
    · set pAnc := anc.getD (st.parent.getD v 0) 0
      have hp_lt : st.parent.getD v 0 < v := hpar_lt v (by omega) (by omega)
      have hpAnc_lt : pAnc < toc.size := hanc_lt _ hp_lt
      set uNew := cot.getD v 0
      obtain ⟨huNew_lt, huNew_toc⟩ := hcom_spec v (by omega) hc
      have huNew_not : uNew ∉ ch.getD pAnc [] := fun hmem => by
        have h := (hch_mem pAnc hpAnc_lt uNew).mp hmem
        rw [huNew_toc] at h; omega
      set ch1 := ch.set! pAnc (uNew :: ch.getD pAnc [])
      set anc1 := anc.push uNew
      have hrec := ih (v + 1) (by omega) ch1 anc1
        (by simp [ch1, Array.size_setIfInBounds, hch_sz])
        (by simp [anc1, hanc_sz])
        (fun w hw => by
          by_cases hwo : w < v
          · rw [array_getD_push_lt anc uNew 0 (by omega)]; exact hanc_lt w hwo
          · have : w = v := by omega
            subst w
            have : anc1.getD v 0 = uNew := by
              simpa [anc1, hanc_sz] using array_getD_push_eq anc uNew 0
            rwa [this])
        (fun _ => by
          rw [array_getD_push_lt anc uNew 0 (by omega)]
          exact hanc_root (by omega))
        (fun w hw hcw => by
          by_cases hwo : w < v
          · rw [array_getD_push_lt anc uNew 0 (by omega)]; exact hanc_com w hwo hcw
          · have : w = v := by omega
            subst w
            have : anc1.getD v 0 = uNew := by
              simpa [anc1, hanc_sz] using array_getD_push_eq anc uNew 0
            exact this)
        (fun w hw hw0 hcw => by
          by_cases hwo : w < v
          · rw [array_getD_push_lt anc uNew 0 (by omega),
              array_getD_push_lt anc uNew 0 (by have := hpar_lt w hw0 (by omega); omega)]
            exact hanc_non w hwo hw0 hcw
          · have : w = v := by omega
            subst this; simp [hc] at hcw)
        (fun u hu => by
          by_cases hup : pAnc = u
          · subst hup
            rw [array_getD_setIfInBounds_self ch pAnc _ [] (by omega)]
            exact List.nodup_cons.mpr ⟨huNew_not, hch_nd pAnc hpAnc_lt⟩
          · rw [array_getD_setIfInBounds_ne ch pAnc u _ [] hup]
            exact hch_nd u hu)
        (fun u hu c => by
          by_cases hup : pAnc = u
          · subst hup
            rw [array_getD_setIfInBounds_self ch pAnc _ [] (by omega), List.mem_cons,
              hch_mem pAnc hpAnc_lt c]
            constructor
            · rintro (rfl | ⟨h1, h2, h3, h4⟩)
              · refine ⟨huNew_lt, by rw [huNew_toc]; omega, by rw [huNew_toc]; omega, ?_⟩
                rw [huNew_toc, array_getD_push_lt anc uNew 0 (by omega)]
              · refine ⟨h1, h2, by omega, ?_⟩
                have := hpar_lt (toc.getD c 0) h2 (by omega)
                rw [array_getD_push_lt anc uNew 0 (by omega)]
                exact h4
            · rintro ⟨h1, h2, h3, h4⟩
              by_cases hcv : toc.getD c 0 < v
              · right
                have := hpar_lt (toc.getD c 0) h2 (by omega)
                rw [array_getD_push_lt anc uNew 0 (by omega)] at h4
                exact ⟨h1, h2, hcv, h4⟩
              · left
                have hce : toc.getD c 0 = v := by omega
                have hcot_c := (htoc_spec c h1).2.2
                rw [hce] at hcot_c
                exact hcot_c.symm
          · rw [array_getD_setIfInBounds_ne ch pAnc u _ [] hup, hch_mem u hu c]
            constructor
            · rintro ⟨h1, h2, h3, h4⟩
              have := hpar_lt (toc.getD c 0) h2 (by omega)
              rw [array_getD_push_lt anc uNew 0 (by omega)]
              exact ⟨h1, h2, by omega, h4⟩
            · rintro ⟨h1, h2, h3, h4⟩
              by_cases hcv : toc.getD c 0 < v
              · have := hpar_lt (toc.getD c 0) h2 (by omega)
                rw [array_getD_push_lt anc uNew 0 (by omega)] at h4
                exact ⟨h1, h2, hcv, h4⟩
              · exfalso
                have hce : toc.getD c 0 = v := by omega
                rw [hce, array_getD_push_lt anc uNew 0 (by omega)] at h4
                exact hup h4)
      exact hrec
    · set pAnc := anc.getD (st.parent.getD v 0) 0
      have hp_lt : st.parent.getD v 0 < v := hpar_lt v (by omega) (by omega)
      have hpAnc_lt : pAnc < toc.size := hanc_lt _ hp_lt
      have hc_false : isComTrieLin st v = false := Bool.eq_false_iff.mpr hc
      set anc1 := anc.push pAnc
      have hrec := ih (v + 1) (by omega) ch anc1 hch_sz (by simp [anc1, hanc_sz])
        (fun w hw => by
          by_cases hwo : w < v
          · rw [array_getD_push_lt anc pAnc 0 (by omega)]; exact hanc_lt w hwo
          · have : w = v := by omega
            subst w
            have : anc1.getD v 0 = pAnc := by
              simpa [anc1, hanc_sz] using array_getD_push_eq anc pAnc 0
            rwa [this])
        (fun _ => by
          rw [array_getD_push_lt anc pAnc 0 (by omega)]
          exact hanc_root (by omega))
        (fun w hw hcw => by
          by_cases hwo : w < v
          · rw [array_getD_push_lt anc pAnc 0 (by omega)]; exact hanc_com w hwo hcw
          · have : w = v := by omega
            subst w; exact absurd hcw hc)
        (fun w hw hw0 hcw => by
          by_cases hwo : w < v
          · rw [array_getD_push_lt anc pAnc 0 (by omega),
              array_getD_push_lt anc pAnc 0 (by have := hpar_lt w hw0 (by omega); omega)]
            exact hanc_non w hwo hw0 hcw
          · have : w = v := by omega
            subst w
            rw [show anc1.getD v 0 = pAnc by
                simpa [anc1, hanc_sz] using array_getD_push_eq anc pAnc 0,
              array_getD_push_lt anc pAnc 0 (by omega)] )
        hch_nd
        (fun u hu c => by
          rw [hch_mem u hu c]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            have := hpar_lt (toc.getD c 0) h2 (by omega)
            rw [array_getD_push_lt anc pAnc 0 (by omega)]
            exact ⟨h1, h2, by omega, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            have hne : toc.getD c 0 ≠ v := fun heq => by
              have := (htoc_spec c h1).2.1
              rw [heq] at this; exact hc this
            have hcv : toc.getD c 0 < v := by omega
            have := hpar_lt (toc.getD c 0) h2 (by omega)
            rw [array_getD_push_lt anc pAnc 0 (by omega)] at h4
            exact ⟨h1, h2, hcv, h4⟩)
      exact hrec

private theorem buildDesAux_spec (st : LinTrieState) (cot : Array ℕ) (numCom : ℕ)
    (hfc_gt : ∀ v < st.numNodes, isComTrieLin st v = false →
      v < st.firstChild.getD v 0 ∧ st.firstChild.getD v 0 < st.numNodes)
    (hcom_lt : ∀ v < st.numNodes, isComTrieLin st v = true → cot.getD v 0 < numCom)
    (k : ℕ) (hk : k ≤ st.numNodes) (desArr : Array ℕ) (hsz : desArr.size = st.numNodes)
    (hdone : ∀ v, k ≤ v → v < st.numNodes →
      desArr.getD v 0 < numCom ∧
      (isComTrieLin st v = true → desArr.getD v 0 = cot.getD v 0) ∧
      (isComTrieLin st v = false → desArr.getD v 0 = desArr.getD (st.firstChild.getD v 0) 0)) :
    let res := buildDesAux st cot k desArr
    res.size = st.numNodes ∧
    (∀ v < st.numNodes,
      res.getD v 0 < numCom ∧
      (isComTrieLin st v = true → res.getD v 0 = cot.getD v 0) ∧
      (isComTrieLin st v = false → res.getD v 0 = res.getD (st.firstChild.getD v 0) 0)) := by
  induction k generalizing desArr with
  | zero => exact ⟨hsz, fun v hv => hdone v (Nat.zero_le _) hv⟩
  | succ k' ih =>
    unfold buildDesAux
    set d := if isComTrieLin st k' then cot.getD k' 0 else desArr.getD (st.firstChild.getD k' 0) 0
    set des1 := desArr.set! k' d
    have hd_lt : d < numCom := by
      simp only [d]
      split_ifs with hc
      · exact hcom_lt k' (by omega) hc
      · have hfc := hfc_gt k' (by omega) (Bool.eq_false_iff.mpr hc)
        exact (hdone _ (by omega) hfc.2).1
    refine ih (by omega) des1 (by simp [des1, Array.size_setIfInBounds, hsz]) fun v hv1 hv2 => ?_
    by_cases hvk : v = k'
    · subst v
      rw [array_getD_setIfInBounds_self desArr k' d 0 (by omega)]
      refine ⟨hd_lt, fun hc => by simp [d, hc], fun hc => ?_⟩
      have hfc := hfc_gt k' (by omega) hc
      rw [array_getD_setIfInBounds_ne desArr k' _ d 0 (by omega)]
      simp [d, hc]
    · have hget : des1.getD v 0 = desArr.getD v 0 :=
        array_getD_setIfInBounds_ne desArr k' v d 0 (Ne.symm hvk)
      obtain ⟨h1, h2, h3⟩ := hdone v (by omega) hv2
      refine ⟨hget ▸ h1, fun hc => hget.trans (h2 hc), fun hc => ?_⟩
      have hfc := hfc_gt v hv2 hc
      rw [hget, array_getD_setIfInBounds_ne desArr k' _ d 0 (by omega)]
      exact h3 hc

/-- Full semantic specification of `buildLinearComTrie` tying `trieOfCom`, `comChildren`, and
`desArr` 1-to-1 to `IsComTrieNode S'`, immediate `ComTrie` children, and `des S'`. -/
theorem buildLinearComTrie_spec (S' : List (List ℕ)) (ord : List ℕ)
    (hnonempty : ∀ s ∈ S', 0 < s.length)
    (hperm : ord.Perm (List.range S'.length))
    (hlex : ord.Pairwise (fun i j =>
      ∃ (hi : i < S'.length) (hj : j < S'.length), List.Lex (· < ·) S'[i] S'[j])) :
    let st := buildLinearTrie S' ord
    let cr := buildLinearComTrie st
    0 < cr.numCom ∧
    cr.comOfTrie.size = st.numNodes ∧
    cr.trieOfCom.size = cr.numCom ∧
    cr.comChildren.size = cr.numCom ∧
    cr.desArr.size = st.numNodes ∧
    cr.trieOfCom.getD 0 0 = 0 ∧
    (∀ u < cr.numCom, cr.trieOfCom.getD u 0 < st.numNodes ∧
      IsComTrieNode S' (st.nodeStr S' (cr.trieOfCom.getD u 0))) ∧
    (∀ u₁ < cr.numCom, ∀ u₂ < cr.numCom,
      st.nodeStr S' (cr.trieOfCom.getD u₁ 0) = st.nodeStr S' (cr.trieOfCom.getD u₂ 0) → u₁ = u₂) ∧
    (∀ w, IsComTrieNode S' w → ∃ u < cr.numCom, st.nodeStr S' (cr.trieOfCom.getD u 0) = w) ∧
    (∀ u < cr.numCom, (cr.comChildren.getD u []).Nodup) ∧
    (∀ u < cr.numCom, ∀ c, c ∈ cr.comChildren.getD u [] ↔
      c < cr.numCom ∧
      let su := st.nodeStr S' (cr.trieOfCom.getD u 0)
      let sc := st.nodeStr S' (cr.trieOfCom.getD c 0)
      su <+: sc ∧ su ≠ sc ∧ ∀ w, IsComTrieNode S' w → su <+: w → w <+: sc → w = su ∨ w = sc) ∧
    (∀ v < st.numNodes, cr.desArr.getD v 0 < cr.numCom ∧
      st.nodeStr S' (cr.trieOfCom.getD (cr.desArr.getD v 0) 0) = des S' (st.nodeStr S' v)) := by
  have hst := buildLinearTrie_spec S' ord hnonempty hperm hlex
  set st := buildLinearTrie S' ord
  obtain ⟨hpos, _, _, _, _, _, _, _, hroot0, _, _, hmem, hsurj, hinj, hpar, hcc, hfc, hsid, _, _⟩ :=
    hst
  have hmem_isNode : ∀ v < st.numNodes, IsNode S' (st.nodeStr S' v) := fun v hv =>
    (hmem v hv).elim (fun h0 => h0 ▸ isNode_nil S') id
  have hbranch_iff : ∀ v < st.numNodes,
      2 ≤ st.childCount.getD v 0 ↔ IsTrieBranching S' (st.nodeStr S' v) := by
    intro v hv
    rw [hcc v hv, isTrieBranching_iff]
    set cs := (List.range st.numNodes).filter fun c => 0 < c && st.parent.getD c 0 == v
    have hcs_nd : cs.Nodup := List.nodup_range.filter _
    have hcs_mem : ∀ c, c ∈ cs ↔ 0 < c ∧ c < st.numNodes ∧ st.parent.getD c 0 = v := by
      intro c
      simp only [cs, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      tauto
    have hchild_str : ∀ c, c ∈ cs → ∃ a : ℕ, st.nodeStr S' c = st.nodeStr S' v ++ [a] := by
      intro c hc
      obtain ⟨hc0, hclt, hcpar⟩ := (hcs_mem c).mp hc
      have hdl := (hpar c hc0 hclt).2
      rw [hcpar] at hdl
      have hne : st.nodeStr S' c ≠ [] := fun h0 => by
        have := hinj c hclt 0 hpos (h0.trans hroot0.symm); omega
      refine ⟨(st.nodeStr S' c).getLast hne, ?_⟩
      rw [hdl]
      exact (List.dropLast_append_getLast hne).symm
    constructor
    · intro hlen
      cases hcs : cs with
      | nil => simp [hcs] at hlen
      | cons c₁ rest =>
        cases rest with
        | nil => simp [hcs] at hlen
        | cons c₂ _ =>
          have hnd' := List.nodup_cons.mp (hcs ▸ hcs_nd)
          have hne_c : c₁ ≠ c₂ := fun h => hnd'.1 (h ▸ List.mem_cons_self)
          have hc₁ : c₁ ∈ cs := hcs ▸ List.mem_cons_self
          have hc₂ : c₂ ∈ cs := hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self
          obtain ⟨a₁, ha₁⟩ := hchild_str c₁ hc₁
          obtain ⟨a₂, ha₂⟩ := hchild_str c₂ hc₂
          refine ⟨a₁, a₂, fun ha => hne_c (hinj c₁ ((hcs_mem c₁).mp hc₁).2.1 c₂
              ((hcs_mem c₂).mp hc₂).2.1 (ha₁.trans (ha ▸ ha₂.symm))),
            ha₁ ▸ hmem_isNode c₁ ((hcs_mem c₁).mp hc₁).2.1,
            ha₂ ▸ hmem_isNode c₂ ((hcs_mem c₂).mp hc₂).2.1⟩
    · rintro ⟨a₁, a₂, hne_a, hn₁, hn₂⟩
      obtain ⟨c₁, hc₁_lt, hc₁_str⟩ := hsurj _ hn₁
      obtain ⟨c₂, hc₂_lt, hc₂_str⟩ := hsurj _ hn₂
      have hc₁_pos : 0 < c₁ := by
        by_contra h0
        have : c₁ = 0 := by omega
        subst this
        have := congrArg List.length (hroot0.symm.trans hc₁_str)
        simp at this
      have hc₂_pos : 0 < c₂ := by
        by_contra h0
        have : c₂ = 0 := by omega
        subst this
        have := congrArg List.length (hroot0.symm.trans hc₂_str)
        simp at this
      have hc₁_par : st.parent.getD c₁ 0 = v := by
        have hdl := (hpar c₁ hc₁_pos hc₁_lt).2
        rw [hc₁_str, List.dropLast_concat] at hdl
        exact hinj _ (by have := (hpar c₁ hc₁_pos hc₁_lt).1; omega) v hv hdl
      have hc₂_par : st.parent.getD c₂ 0 = v := by
        have hdl := (hpar c₂ hc₂_pos hc₂_lt).2
        rw [hc₂_str, List.dropLast_concat] at hdl
        exact hinj _ (by have := (hpar c₂ hc₂_pos hc₂_lt).1; omega) v hv hdl
      have hc₁_mem : c₁ ∈ cs := (hcs_mem c₁).mpr ⟨hc₁_pos, hc₁_lt, hc₁_par⟩
      have hc₂_mem : c₂ ∈ cs := (hcs_mem c₂).mpr ⟨hc₂_pos, hc₂_lt, hc₂_par⟩
      have hne_c : c₁ ≠ c₂ := fun heq => by
        have hstr := hc₁_str.symm.trans (heq ▸ hc₂_str)
        have := List.append_cancel_left hstr
        exact hne_a (List.singleton_inj.mp this)
      cases hcs : cs with
      | nil => rw [hcs] at hc₁_mem; simp at hc₁_mem
      | cons x rest =>
        cases rest with
        | nil =>
          rw [hcs] at hc₁_mem hc₂_mem
          simp only [List.mem_singleton] at hc₁_mem hc₂_mem
          exact absurd (hc₁_mem.trans hc₂_mem.symm) hne_c
        | cons _ _ => simp
  have hisCom_iff : ∀ v < st.numNodes,
      isComTrieLin st v = true ↔ IsComTrieNode S' (st.nodeStr S' v) := by
    intro v hv
    unfold isComTrieLin
    rw [isComTrieNode_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists, decide_eq_true_eq]
    rw [hbranch_iff v hv]
    constructor
    · rintro ((rfl | ⟨i, hi⟩) | hb)
      · exact Or.inl hroot0
      · obtain ⟨hi_lt, hstr⟩ := (hsid v hv i).mp hi
        rw [list_getD_eq S' i [] hi_lt] at hstr
        exact Or.inr (Or.inl (hstr ▸ List.getElem_mem hi_lt))
      · exact Or.inr (Or.inr hb)
    · rintro (h0 | hs | hb)
      · left; left; exact hinj v hv 0 hpos (h0.trans hroot0.symm)
      · left; right
        rcases List.mem_iff_getElem.mp hs with ⟨i, hi, heq⟩
        exact ⟨i, (hsid v hv i).mpr ⟨hi, by rw [list_getD_eq S' i [] hi]; exact heq.symm⟩⟩
      · right; exact hb
  -- Every non-`ComTrie` node has `childCount = 1` (hence `v < firstChild[v] < numNodes`).
  have hnonCom_fc : ∀ v < st.numNodes, isComTrieLin st v = false →
      v < st.firstChild.getD v 0 ∧ st.firstChild.getD v 0 < st.numNodes ∧
      st.parent.getD (st.firstChild.getD v 0) 0 = v ∧
      st.childCount.getD v 0 = 1 := by
    intro v hv hnc
    have hnot : ¬ IsComTrieNode S' (st.nodeStr S' v) := fun h => by
      have := (hisCom_iff v hv).mpr h; simp [hnc] at this
    have hv_ne0 : st.nodeStr S' v ≠ [] := fun h0 => hnot (Or.inl h0)
    have hv_notS : st.nodeStr S' v ∉ S' := fun hs => hnot (Or.inr (Or.inl hs))
    have hv_notB : ¬ IsTrieBranching S' (st.nodeStr S' v) :=
      fun hb => hnot (Or.inr (Or.inr hb))
    have hcc_lt2 : st.childCount.getD v 0 < 2 := by
      by_contra hge
      exact hv_notB ((hbranch_iff v hv).mp (by omega))
    have hcc_pos : 0 < st.childCount.getD v 0 := by
      rcases hmem_isNode v hv with h0 | ⟨s, hs, hpref⟩
      · exact absurd h0 hv_ne0
      · rcases hpref with ⟨t, ht⟩
        cases t with
        | nil =>
          have hveq : st.nodeStr S' v = s := by simpa using ht
          exact absurd (hveq ▸ hs) hv_notS
        | cons a t' =>
          have hn_a : IsNode S' (st.nodeStr S' v ++ [a]) :=
            (isNode_of_mem hs).of_prefix ⟨t', by simpa [List.append_assoc] using ht⟩
          obtain ⟨c, hc_lt, hc_str⟩ := hsurj _ hn_a
          have hc_pos : 0 < c := by
            by_contra h0
            have : c = 0 := by omega
            subst this
            have := congrArg List.length (hroot0.symm.trans hc_str)
            simp at this
          have hc_par : st.parent.getD c 0 = v := by
            have hdl := (hpar c hc_pos hc_lt).2
            rw [hc_str, List.dropLast_concat] at hdl
            exact hinj _ (by have := (hpar c hc_pos hc_lt).1; omega) v hv hdl
          rw [hcc v hv]
          have hcmem : c ∈ (List.range st.numNodes).filter fun c =>
              0 < c && st.parent.getD c 0 == v := by
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq]
            exact ⟨hc_lt, hc_pos, hc_par⟩
          exact List.length_pos_of_mem hcmem
    obtain ⟨h1, h2, h3⟩ := hfc v hv hcc_pos
    exact ⟨h1, h2, h3, by omega⟩
  -- Unpack `buildLinearComTrie`.
  unfold buildLinearComTrie
  dsimp only
  have hass := assignComIdsAux_spec st st.numNodes 0 #[] #[] rfl
    (fun u hu => by simp at hu) (fun _ _ _ h2 => by simp at h2) (fun _ hw => by omega)
  rcases hass_eq : assignComIdsAux st st.numNodes 0 #[] #[] with ⟨cot, toc⟩
  rw [hass_eq] at hass
  obtain ⟨hcot_sz, htoc_spec, htoc_mono, hcom_spec⟩ := hass
  simp only [Nat.zero_add] at hcot_sz htoc_spec hcom_spec
  have hroot_isCom : isComTrieLin st 0 = true := by simp [isComTrieLin]
  obtain ⟨hcot0_lt, htoc_cot0⟩ := hcom_spec 0 hpos hroot_isCom
  have htoc0_eq : toc.getD 0 0 = 0 := by
    by_contra hne0
    have hgt : 0 < toc.getD 0 0 := by omega
    by_cases hc0 : cot.getD 0 0 = 0
    · rw [hc0] at htoc_cot0; exact hne0 htoc_cot0
    · have hmono := htoc_mono 0 (cot.getD 0 0) (by omega) hcot0_lt
      rw [htoc_cot0] at hmono; omega
  have hcot0_eq : cot.getD 0 0 = 0 := by
    have := (htoc_spec 0 (by omega)).2.2
    rwa [htoc0_eq] at this
  have hnumCom_pos : 0 < toc.size := by omega
  have hch_spec := buildComChildrenAux_spec st cot toc
    (fun v hv1 hv2 => (hpar v hv1 hv2).1) htoc_spec hcom_spec ⟨hcot0_eq, htoc0_eq, hnumCom_pos⟩
    st.numNodes 0 (by omega) (Array.replicate toc.size []) #[] (by simp) rfl
    (fun _ hw => by omega) (fun h => by omega) (fun _ hw => by omega) (fun _ hw => by omega)
    (fun u hu => by simp [Array.getD, hu])
    (fun u hu c => by simp [Array.getD, hu])
  rcases hch_eq : buildComChildrenAux st cot st.numNodes 0 (Array.replicate toc.size []) #[] with
    ⟨ch, anc⟩
  rw [hch_eq] at hch_spec
  obtain ⟨hch_sz, hanc_sz, hanc_lt, hanc_root, hanc_com, hanc_non, hch_nd, hch_mem⟩ := hch_spec
  have hdes_spec := buildDesAux_spec st cot toc.size
    (fun v hv hnc => ⟨(hnonCom_fc v hv hnc).1, (hnonCom_fc v hv hnc).2.1⟩)
    (fun v hv hc => (hcom_spec v hv hc).1)
    st.numNodes le_rfl (Array.replicate st.numNodes 0) (by simp) (fun v h1 h2 => by omega)
  set desArr := buildDesAux st cot st.numNodes (Array.replicate st.numNodes 0)
  obtain ⟨hdes_sz, hdes_eq⟩ := hdes_spec
  -- Helper: `anc[v]` represents the longest `ComTrie` prefix of `nodeStr v`.
  have hanc_char : ∀ v < st.numNodes,
      let aStr := st.nodeStr S' (toc.getD (anc.getD v 0) 0)
      aStr <+: st.nodeStr S' v ∧
      ∀ w, IsComTrieNode S' w → w <+: st.nodeStr S' v → w <+: aStr := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro hv
      by_cases hcv : isComTrieLin st v = true
      · have hanc_v := hanc_com v hv hcv
        have htoc_v := (hcom_spec v hv hcv).2
        dsimp only
        rw [hanc_v, htoc_v]
        exact ⟨List.prefix_rfl, fun _ _ hp => hp⟩
      · have hnc : isComTrieLin st v = false := Bool.eq_false_iff.mpr hcv
        have hv0 : 0 < v := by
          by_contra h0
          have : v = 0 := by omega
          subst this; simp [hroot_isCom] at hcv
        have hpar_v := hpar v hv0 hv
        have hrec := ih (st.parent.getD v 0) hpar_v.1 (by omega)
        dsimp only at hrec ⊢
        rw [hanc_non v hv hv0 hnc]
        refine ⟨hrec.1.trans (hpar_v.2 ▸ List.dropLast_prefix _), fun w hw hwp => ?_⟩
        apply hrec.2 w hw
        have hne_wv : w ≠ st.nodeStr S' v := fun heq => hcv ((hisCom_iff v hv).mpr (heq ▸ hw))
        rcases hwp with ⟨t, ht⟩
        cases t with
        | nil => exact absurd (by simpa using ht) hne_wv
        | cons a t' =>
          have hlen_lt : w.length < (st.nodeStr S' v).length := by
            have := congrArg List.length ht; simp at this; omega
          rw [hpar_v.2, List.dropLast_eq_take]
          have htake := congrArg (List.take ((st.nodeStr S' v).length - 1)) ht
          have hlt_le : w.length ≤ (st.nodeStr S' v).length - 1 := by omega
          have h1 : (w ++ a :: t').take ((st.nodeStr S' v).length - 1) =
              w ++ (a :: t').take ((st.nodeStr S' v).length - 1 - w.length) := by
            rw [List.take_append, List.take_of_length_le hlt_le]
          rw [h1] at htake
          exact ⟨(a :: t').take ((st.nodeStr S' v).length - 1 - w.length), htake⟩
  -- Helper: `desArr[v]` equals `des S' (nodeStr v)`.
  have hdes_char : ∀ d v, st.numNodes - v = d → v < st.numNodes →
      st.nodeStr S' (toc.getD (desArr.getD v 0) 0) = des S' (st.nodeStr S' v) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hd hv
      by_cases hcv : isComTrieLin st v = true
      · rw [(hdes_eq v hv).2.1 hcv, (hcom_spec v hv hcv).2]
        exact (des_of_isComTrieNode ((hisCom_iff v hv).mp hcv)).symm
      · have hnc : isComTrieLin st v = false := Bool.eq_false_iff.mpr hcv
        obtain ⟨hfc_gt, hfc_lt, hfc_par, hfc_cc⟩ := hnonCom_fc v hv hnc
        rw [(hdes_eq v hv).2.2 hnc]
        set c := st.firstChild.getD v 0
        have hrec := ih (st.numNodes - c) (by omega) c rfl hfc_lt
        rw [hrec]
        have hvc_pref : st.nodeStr S' v <+: st.nodeStr S' c := by
          have hdl := (hpar c (by omega) hfc_lt).2
          rw [hfc_par] at hdl
          rw [hdl]; exact List.dropLast_prefix _
        have huniq : ∀ w, IsComTrieNode S' w → st.nodeStr S' v <+: w →
            st.nodeStr S' c <+: w := by
          intro w hw hvw
          have hne_wv : w ≠ st.nodeStr S' v := fun heq => hcv ((hisCom_iff v hv).mpr (heq ▸ hw))
          rcases hvw with ⟨t, ht⟩
          cases t with
          | nil => exact absurd (by simpa using ht.symm) hne_wv
          | cons a t' =>
            have hwa : IsNode S' (st.nodeStr S' v ++ [a]) :=
              hw.isNode.of_prefix ⟨t', by simpa [List.append_assoc] using ht⟩
            obtain ⟨c', hc'_lt, hc'_str⟩ := hsurj _ hwa
            have hc'_pos : 0 < c' := by
              by_contra h0
              have : c' = 0 := by omega
              subst this
              have := congrArg List.length (hroot0.symm.trans hc'_str)
              simp at this
            have hc'_par : st.parent.getD c' 0 = v := by
              have hdl := (hpar c' hc'_pos hc'_lt).2
              rw [hc'_str, List.dropLast_concat] at hdl
              exact hinj _ (by have := (hpar c' hc'_pos hc'_lt).1; omega) v hv hdl
            have hcs_len : ((List.range st.numNodes).filter fun x =>
                0 < x && st.parent.getD x 0 == v).length = 1 := by
              rw [← hcc v hv]; exact hfc_cc
            have hc_in : c ∈ (List.range st.numNodes).filter fun x =>
                0 < x && st.parent.getD x 0 == v := by
              simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
                beq_iff_eq]
              exact ⟨hfc_lt, by omega, hfc_par⟩
            have hc'_in : c' ∈ (List.range st.numNodes).filter fun x =>
                0 < x && st.parent.getD x 0 == v := by
              simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
                beq_iff_eq]
              exact ⟨hc'_lt, hc'_pos, hc'_par⟩
            have hceq : c = c' := by
              cases hL : ((List.range st.numNodes).filter fun x =>
                  0 < x && st.parent.getD x 0 == v) with
              | nil => rw [hL] at hc_in; simp at hc_in
              | cons x rest =>
                cases rest with
                | nil =>
                  rw [hL] at hc_in hc'_in
                  simp only [List.mem_singleton] at hc_in hc'_in
                  exact hc_in.trans hc'_in.symm
                | cons _ _ => rw [hL] at hcs_len; simp at hcs_len
            rw [hceq, hc'_str]
            exact ⟨t', by simpa [List.append_assoc] using ht⟩
        exact eq_des (des_mem_comTrieNodes (hmem_isNode c hfc_lt))
          (hvc_pref.trans (prefix_des (hmem_isNode c hfc_lt)))
          (fun w hw hvw => (des_prefix_of_comTrie hw (huniq w hw hvw)).length_le)
  dsimp only
  refine ⟨hnumCom_pos, hcot_sz, rfl, hch_sz, hdes_sz, htoc0_eq,
    fun u hu => ⟨(htoc_spec u hu).1, (hisCom_iff _ (htoc_spec u hu).1).mp (htoc_spec u hu).2.1⟩,
    fun u₁ hu₁ u₂ hu₂ heq => by
      have ht := hinj _ (htoc_spec u₁ hu₁).1 _ (htoc_spec u₂ hu₂).1 heq
      have h1 := (htoc_spec u₁ hu₁).2.2
      have h2 := (htoc_spec u₂ hu₂).2.2
      rw [ht] at h1; exact h1.symm.trans h2,
    fun w hw => by
      obtain ⟨v, hv, hvs⟩ := hsurj w hw.isNode
      have hcv := (hisCom_iff v hv).mpr (hvs ▸ hw)
      obtain ⟨hu_lt, htoc_u⟩ := hcom_spec v hv hcv
      exact ⟨cot.getD v 0, hu_lt, by rw [htoc_u, hvs]⟩,
    hch_nd,
    fun u hu c => by
      rw [hch_mem u hu c]
      constructor
      · rintro ⟨hc_lt, hc_pos, hanc_eq⟩
        set vc := toc.getD c 0
        have hvc_lt : vc < st.numNodes := (htoc_spec c hc_lt).1
        have hpar_vc := hpar vc hc_pos hvc_lt
        have hanc_p := hanc_char (st.parent.getD vc 0) (by omega)
        dsimp only at hanc_p ⊢
        rw [hanc_eq] at hanc_p
        refine ⟨hc_lt, hanc_p.1.trans (hpar_vc.2 ▸ List.dropLast_prefix _), ?_, ?_⟩
        · intro heq
          have hlen := (hanc_p.1).length_le
          rw [heq, hpar_vc.2, List.length_dropLast] at hlen
          have hvc_ne : st.nodeStr S' vc ≠ [] := fun h0 => by
            have := hinj vc hvc_lt 0 hpos (h0.trans hroot0.symm); omega
          have := List.length_pos_of_ne_nil hvc_ne
          omega
        · intro w hw huw hwc
          by_cases hweq : w = st.nodeStr S' vc
          · exact Or.inr hweq
          · left
            rcases hwc with ⟨t, ht⟩
            cases t with
            | nil => exact absurd (by simpa using ht) hweq
            | cons a t' =>
              have hlen_lt : w.length < (st.nodeStr S' vc).length := by
                have := congrArg List.length ht; simp at this; omega
              have hwp : w <+: st.nodeStr S' (st.parent.getD vc 0) := by
                rw [hpar_vc.2, List.dropLast_eq_take]
                have htake := congrArg (List.take ((st.nodeStr S' vc).length - 1)) ht
                have hlt_le : w.length ≤ (st.nodeStr S' vc).length - 1 := by omega
                rw [List.take_append, List.take_of_length_le hlt_le] at htake
                exact ⟨_, htake⟩
              have hwu := hanc_p.2 w hw hwp
              exact huw.eq_of_length (Nat.le_antisymm huw.length_le hwu.length_le) |>.symm
      · rintro ⟨hc_lt, huc, hne, hmid⟩
        set vc := toc.getD c 0
        have hvc_lt : vc < st.numNodes := (htoc_spec c hc_lt).1
        have hvc_pos : 0 < vc := by
          by_contra h0
          have hv0 : vc = 0 := by omega
          have h0str : st.nodeStr S' vc = [] := hv0 ▸ hroot0
          rw [h0str] at huc hne
          exact hne (List.prefix_nil.mp huc)
        have hpar_vc := hpar vc hvc_pos hvc_lt
        have hanc_p := hanc_char (st.parent.getD vc 0) (by omega)
        dsimp only at hanc_p
        set a := anc.getD (st.parent.getD vc 0) 0
        have ha_lt : a < toc.size := hanc_lt _ (by omega)
        have ha_com : IsComTrieNode S' (st.nodeStr S' (toc.getD a 0)) :=
          (hisCom_iff _ (htoc_spec a ha_lt).1).mp (htoc_spec a ha_lt).2.1
        have hu_com : IsComTrieNode S' (st.nodeStr S' (toc.getD u 0)) :=
          (hisCom_iff _ (htoc_spec u hu).1).mp (htoc_spec u hu).2.1
        have hup : st.nodeStr S' (toc.getD u 0) <+: st.nodeStr S' (st.parent.getD vc 0) := by
          rcases huc with ⟨t, ht⟩
          cases t with
          | nil => exact absurd (by simpa using ht) hne
          | cons ch t' =>
            have hlen_lt : (st.nodeStr S' (toc.getD u 0)).length < (st.nodeStr S' vc).length := by
              have hlen := congrArg List.length ht
              rw [List.length_append, List.length_cons] at hlen
              omega
            rw [hpar_vc.2, List.dropLast_eq_take]
            have htake := congrArg (List.take ((st.nodeStr S' vc).length - 1)) ht
            have hlt_le : (st.nodeStr S' (toc.getD u 0)).length ≤
                (st.nodeStr S' vc).length - 1 := by omega
            rw [List.take_append, List.take_of_length_le hlt_le] at htake
            exact ⟨_, htake⟩
        have hua : st.nodeStr S' (toc.getD u 0) <+: st.nodeStr S' (toc.getD a 0) :=
          hanc_p.2 _ hu_com hup
        have hac : st.nodeStr S' (toc.getD a 0) <+: st.nodeStr S' vc :=
          hanc_p.1.trans (hpar_vc.2 ▸ List.dropLast_prefix _)
        have hane_c : st.nodeStr S' (toc.getD a 0) ≠ st.nodeStr S' vc := by
          intro heq
          have hlen := hanc_p.1.length_le
          rw [heq, hpar_vc.2, List.length_dropLast] at hlen
          have hvc_ne : st.nodeStr S' vc ≠ [] := fun h0 => by
            have := hinj vc hvc_lt 0 hpos (h0.trans hroot0.symm); omega
          have := List.length_pos_of_ne_nil hvc_ne
          omega
        have hau_str : st.nodeStr S' (toc.getD a 0) = st.nodeStr S' (toc.getD u 0) :=
          (hmid _ ha_com hua hac).resolve_right hane_c
        have hau_t := hinj _ (htoc_spec a ha_lt).1 _ (htoc_spec u hu).1 hau_str
        have hau : a = u := by
          have h1 := (htoc_spec a ha_lt).2.2
          have h2 := (htoc_spec u hu).2.2
          rw [hau_t] at h1; exact h1.symm.trans h2
        exact ⟨hc_lt, hvc_pos, hau⟩,
    fun v hv => ⟨(hdes_eq v hv).1, hdes_char (st.numNodes - v) v rfl hv⟩⟩

end LinearComTrie

end Papers.arxiv_2407_17814

