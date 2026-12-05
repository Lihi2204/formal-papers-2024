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


public import Papers.arxiv_2407_17814.LinearFlink
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Integer-Alphabet Static APSP Theorems (Theorem 1, Theorem 4 & Corollary 1)

Assembles `StaticAPSPIndex (Fin σ) S` in `O((c + 1) * n)` time and `O(n)` space for polynomial
integer alphabets `σ ≤ (n + 1)^c`, proving the integer-alphabet branches of Theorem 1, Theorem 4,
and Corollary 1 (`main.tex:448–456, 663–723`).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Section 3: Linear-Time Static Index and Integer-Alphabet Theorems 1, 4 & Corollary 1 -/

section IntegerAlphabetTheorems

/-- Original-alphabet string label represented by trie node `v` of `st`. -/
def LinTrieState.nodeStrOrig {σ : ℕ} (S : List (List (Fin σ))) (st : LinTrieState)
    (v : ℕ) : List (Fin σ) :=
  if v = 0 then []
  else
    let p := st.rep.getD v (0, 0)
    (S.getD p.1 []).take p.2

/-- Compute `strNodeArr` mapping each string index `i` to the trie node `v` with
`strId[v] = some i`. -/
def buildStrNodeArr (st : LinTrieState) (k : ℕ) : Array ℕ :=
  (List.range st.numNodes).foldl (fun (arr : Array ℕ) v =>
    match st.strId.getD v none with
    | none => arr
    | some i => arr.set! i v) (Array.replicate k 0)

private theorem buildStrNodeArr_spec (st : LinTrieState) (k : ℕ)
    (huniq : ∀ u < st.numNodes, ∀ v < st.numNodes, ∀ i,
      st.strId.getD u none = some i → st.strId.getD v none = some i → u = v)
    (hex : ∀ i < k, ∃ v < st.numNodes, st.strId.getD v none = some i) :
    (buildStrNodeArr st k).size = k ∧
    ∀ i < k, (buildStrNodeArr st k).getD i 0 < st.numNodes ∧
      st.strId.getD ((buildStrNodeArr st k).getD i 0) none = some i := by
  have haux : ∀ n ≤ st.numNodes,
      let arr := (List.range n).foldl (fun (arr : Array ℕ) v =>
        match st.strId.getD v none with
        | none => arr
        | some i => arr.set! i v) (Array.replicate k 0)
      arr.size = k ∧
      ∀ v < n, ∀ i < k, st.strId.getD v none = some i → arr.getD i 0 = v := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simp, fun _ hv => by omega⟩
    | succ n' ih =>
      intro hle
      obtain ⟨hsz, hprev⟩ := ih (by omega)
      set arr0 := (List.range n').foldl (fun (arr : Array ℕ) v =>
        match st.strId.getD v none with
        | none => arr
        | some i => arr.set! i v) (Array.replicate k 0)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      cases hs : st.strId.getD n' none with
      | none =>
        refine ⟨hsz, fun v hv i hi hvi => ?_⟩
        by_cases hvn : v < n'
        · exact hprev v hvn i hi hvi
        · have : v = n' := by omega
          subst this; rw [hs] at hvi; simp at hvi
      | some j =>
        refine ⟨by rw [Array.size_set!]; exact hsz, fun v hv i hi hvi => ?_⟩
        by_cases hij : j = i
        · subst hij
          have hv_eq : v = n' := huniq v (by omega) n' (by omega) j hvi hs
          subst hv_eq
          exact array_getD_setIfInBounds_self arr0 j v 0 (by omega)
        · rw [array_getD_setIfInBounds_ne arr0 j i n' 0 hij]
          have hvn : v < n' := by
            by_contra hge
            have : v = n' := by omega
            subst this; rw [hs] at hvi; injection hvi with hji; exact hij hji
          exact hprev v hvn i hi hvi
  obtain ⟨hsz, hall⟩ := haux st.numNodes le_rfl
  refine ⟨hsz, fun i hi => ?_⟩
  obtain ⟨v, hv, hvi⟩ := hex i hi
  have heq := hall v hv i hi hvi
  change (buildStrNodeArr st k).getD i 0 = v at heq
  rw [heq]; exact ⟨hv, hvi⟩

/-- Build a complete valid `StaticAPSPIndex (Fin σ) S` in `O((c + 1) * totalLen S)` RAM
operations for any integer alphabet `σ ≤ (totalLen S + 1)^c`. -/
private def mkLinearStaticIndex {σ : ℕ} (S : List (List (Fin σ)))
    (st : LinTrieState) (cr : LinComTrieResult) (fl strNodeArr : Array ℕ) :
    StaticAPSPIndex (Fin σ) S :=
  let nTrie := max st.numNodes 1
  let nCom := max cr.numCom 1
  { numTrieNodes := nTrie
    numTrieNodes_pos := by omega
    trieStr := fun v => st.nodeStrOrig S v.val
    trieDepth := fun v => st.depth.getD v.val 0
    flink := fun v =>
      let w := fl.getD v.val 0
      if h : w < nTrie then ⟨w, h⟩ else ⟨0, by omega⟩
    strNode := fun i =>
      let w := strNodeArr.getD i.val 0
      if h : w < nTrie then ⟨w, h⟩ else ⟨0, by omega⟩
    numComNodes := nCom
    numComNodes_pos := by omega
    comStr := fun u => st.nodeStrOrig S (cr.trieOfCom.getD u.val 0)
    comChildren := fun u =>
      (cr.comChildren.getD u.val []).filterMap fun ch =>
        if h : ch < nCom then some ⟨ch, h⟩ else none
    comId := fun u =>
      match st.strId.getD (cr.trieOfCom.getD u.val 0) none with
      | none => none
      | some i => if h : i < S.length then some ⟨i, h⟩ else none
    desNode := fun v =>
      let u := cr.desArr.getD v.val 0
      if h : u < nCom then ⟨u, h⟩ else ⟨0, by omega⟩ }

/-- Constructs the linear-time static APSP index (`AC(𝒮)` + `ComTrie(𝒮)` + `des`) over an integer
alphabet `Fin σ` using `c`-pass alphabet reduction, DC3/radix string sorting, and linear failure
links (`main.tex:448–456, 663–671`). -/
def buildLinearStaticIndex {σ : ℕ} (S : List (List (Fin σ))) (c : ℕ) :
    StaticAPSPIndex (Fin σ) S × ℕ :=
  let (S', cRed) := reduceAlphabet S c
  let maxChar := totalLen S
  let (ord, cSort) := sortStringsLinear S' maxChar
  let st := buildLinearTrie S' ord
  let cr := buildLinearComTrie st
  let (fl, cFl) := computeLinearFlinks S' maxChar st
  let strNodeArr := buildStrNodeArr st S.length
  let idx := mkLinearStaticIndex S st cr fl strNodeArr
  (idx, cRed + cSort + st.cost + cr.cost + cFl + st.numNodes)

private theorem mkLinearStaticIndex_valid {σ : ℕ} (S : List (List (Fin σ)))
    (S' : List (List ℕ)) (hiso : CharIso S S') (hS'_ne : ∀ s ∈ S', 0 < s.length)
    (st : LinTrieState) (cr : LinComTrieResult) (fl strNodeArr : Array ℕ)
    (hnum_pos : 1 ≤ st.numNodes) (hnumCom_pos : 1 ≤ cr.numCom)
    (hdep_eq : ∀ v < st.numNodes, st.depth.getD v 0 = (st.nodeStr S' v).length)
    (hmem : ∀ v < st.numNodes, st.nodeStr S' v = [] ∨ IsNode S' (st.nodeStr S' v))
    (hsurj : ∀ w, IsNode S' w → ∃ v < st.numNodes, st.nodeStr S' v = w)
    (hinj : ∀ u < st.numNodes, ∀ v < st.numNodes, st.nodeStr S' u = st.nodeStr S' v → u = v)
    (hsid : ∀ v < st.numNodes, ∀ i,
      st.strId.getD v none = some i ↔ i < S'.length ∧ st.nodeStr S' v = S'.getD i [])
    (htoc0 : cr.trieOfCom.getD 0 0 = 0)
    (htoc_com : ∀ u < cr.numCom,
      cr.trieOfCom.getD u 0 < st.numNodes ∧
      IsComTrieNode S' (st.nodeStr S' (cr.trieOfCom.getD u 0)))
    (htoc_inj : ∀ u₁ < cr.numCom, ∀ u₂ < cr.numCom,
      st.nodeStr S' (cr.trieOfCom.getD u₁ 0) = st.nodeStr S' (cr.trieOfCom.getD u₂ 0) → u₁ = u₂)
    (htoc_surj : ∀ w, IsComTrieNode S' w →
      ∃ u < cr.numCom, st.nodeStr S' (cr.trieOfCom.getD u 0) = w)
    (hch_nd : ∀ u < cr.numCom, (cr.comChildren.getD u []).Nodup)
    (hch_spec : ∀ u < cr.numCom, ∀ c,
      c ∈ cr.comChildren.getD u [] ↔
        c < cr.numCom ∧
        st.nodeStr S' (cr.trieOfCom.getD u 0) <+: st.nodeStr S' (cr.trieOfCom.getD c 0) ∧
        st.nodeStr S' (cr.trieOfCom.getD u 0) ≠ st.nodeStr S' (cr.trieOfCom.getD c 0) ∧
        ∀ w, IsComTrieNode S' w →
          st.nodeStr S' (cr.trieOfCom.getD u 0) <+: w →
          w <+: st.nodeStr S' (cr.trieOfCom.getD c 0) →
          w = st.nodeStr S' (cr.trieOfCom.getD u 0) ∨ w = st.nodeStr S' (cr.trieOfCom.getD c 0))
    (hdes_spec : ∀ v < st.numNodes,
      cr.desArr.getD v 0 < cr.numCom ∧
      st.nodeStr S' (cr.trieOfCom.getD (cr.desArr.getD v 0) 0) = des S' (st.nodeStr S' v))
    (hfl_spec : ∀ v < st.numNodes,
      fl.getD v 0 < st.numNodes ∧
      st.nodeStr S' (fl.getD v 0) = failure S' (st.nodeStr S' v))
    (hstrNode_spec : strNodeArr.size = S.length ∧
      ∀ i < S.length, strNodeArr.getD i 0 < st.numNodes ∧
        st.strId.getD (strNodeArr.getD i 0) none = some i)
    (hrep_orig : ∀ v < st.numNodes,
      (v = 0 ∧ st.nodeStr S' v = [] ∧ st.nodeStrOrig S v = []) ∨
      (∃ (i : ℕ) (hi : i < S.length) (m : ℕ) (_hm : m ≤ S[i].length),
        st.nodeStr S' v = (S'[i]'(hiso.length_eq ▸ hi)).take m ∧
        st.nodeStrOrig S v = S[i].take m))
    (hlen_orig : ∀ v < st.numNodes, (st.nodeStrOrig S v).length = (st.nodeStr S' v).length)
    (heq_orig_iff : ∀ u < st.numNodes, ∀ v < st.numNodes,
      st.nodeStrOrig S u = st.nodeStrOrig S v ↔ st.nodeStr S' u = st.nodeStr S' v)
    (hpref_orig_iff : ∀ u < st.numNodes, ∀ v < st.numNodes,
      st.nodeStrOrig S u <+: st.nodeStrOrig S v ↔ st.nodeStr S' u <+: st.nodeStr S' v)
    (hsuff_orig_iff : ∀ u < st.numNodes, ∀ v < st.numNodes,
      st.nodeStrOrig S u <:+ st.nodeStrOrig S v ↔ st.nodeStr S' u <:+ st.nodeStr S' v)
    (hmem_orig : ∀ v < st.numNodes, IsNode S (st.nodeStrOrig S v))
    (hsurj_orig : ∀ w, IsNode S w → ∃ v < st.numNodes, st.nodeStrOrig S v = w)
    (hisCom_orig_iff : ∀ v < st.numNodes,
      IsComTrieNode S (st.nodeStrOrig S v) ↔ IsComTrieNode S' (st.nodeStr S' v)) :
    (mkLinearStaticIndex S st cr fl strNodeArr).Valid := by
  have hmax_t : max st.numNodes 1 = st.numNodes := Nat.max_eq_left hnum_pos
  have hmax_c : max cr.numCom 1 = cr.numCom := Nat.max_eq_left hnumCom_pos
  set idx := mkLinearStaticIndex S st cr fl strNodeArr
  have hidx_t : idx.numTrieNodes = st.numNodes := hmax_t
  have hidx_c : idx.numComNodes = cr.numCom := hmax_c
  exact {
    trieRoot := by simp [idx, mkLinearStaticIndex, LinTrieState.nodeStrOrig]
    trieStr_inj := fun u v heq => by
      have hu : u.val < st.numNodes := hidx_t ▸ u.isLt
      have hv : v.val < st.numNodes := hidx_t ▸ v.isLt
      exact Fin.ext (hinj u.val hu v.val hv ((heq_orig_iff u.val hu v.val hv).mp heq))
    trieStr_mem := fun v => hmem_orig v.val (hidx_t ▸ v.isLt)
    trieStr_surj := fun w hw => by
      obtain ⟨v, hv, hvs⟩ := hsurj_orig w hw
      exact ⟨⟨v, hidx_t.symm ▸ hv⟩, hvs⟩
    trieDepth_eq := fun v => by
      have hv : v.val < st.numNodes := hidx_t ▸ v.isLt
      change st.depth.getD v.val 0 = (st.nodeStrOrig S v.val).length
      rw [hdep_eq v.val hv, hlen_orig v.val hv]
    flink_spec := fun v => by
      have hv : v.val < st.numNodes := hidx_t ▸ v.isLt
      obtain ⟨hf_lt, hf_str⟩ := hfl_spec v.val hv
      have hlt : fl.getD v.val 0 < max st.numNodes 1 := by rw [hmax_t]; exact hf_lt
      have hf_val : (idx.flink v).val = fl.getD v.val 0 := by
        simp only [idx, mkLinearStaticIndex, hlt, ↓reduceDIte]
      change st.nodeStrOrig S (idx.flink v).val = failure S (st.nodeStrOrig S v.val)
      rw [hf_val]
      by_cases hv0 : st.nodeStrOrig S v.val = []
      · have hv0' : st.nodeStr S' v.val = [] := by
          rw [← List.length_eq_zero_iff, ← hlen_orig v.val hv, hv0]; rfl
        rw [hv0, failure_nil]
        rw [hv0', failure_nil] at hf_str
        exact List.eq_nil_of_length_eq_zero (by rw [hlen_orig _ hf_lt, hf_str]; rfl)
      · have hv0' : st.nodeStr S' v.val ≠ [] := fun h0 => hv0 (List.eq_nil_of_length_eq_zero
          (by rw [hlen_orig v.val hv, h0]; rfl))
        rw [eq_failure_iff (P := S) hv0]
        have hf_orig := (eq_failure_iff (P := S') hv0').mp hf_str
        refine ⟨(hsuff_orig_iff _ hf_lt v.val hv).mpr hf_orig.1,
          by rw [hlen_orig _ hf_lt, hlen_orig v.val hv]; exact hf_orig.2.1,
          hmem_orig _ hf_lt, fun x hx_s hx_lt hx_n => ?_⟩
        obtain ⟨vx, hvx, hvx_s⟩ := hsurj_orig x hx_n
        rw [← hvx_s] at hx_s hx_lt ⊢
        rw [hlen_orig vx hvx, hlen_orig _ hf_lt]
        exact hf_orig.2.2.2 (st.nodeStr S' vx) ((hsuff_orig_iff vx hvx v.val hv).mp hx_s)
          (by rw [← hlen_orig vx hvx, ← hlen_orig v.val hv]; exact hx_lt)
          ((hmem vx hvx).elim (fun h0 => h0 ▸ isNode_nil S') id)
    strNode_spec := fun i => by
      obtain ⟨hw_lt, hw_sid⟩ := hstrNode_spec.2 i.val i.isLt
      have hlt : strNodeArr.getD i.val 0 < max st.numNodes 1 := by rw [hmax_t]; exact hw_lt
      have hs_val : (idx.strNode i).val = strNodeArr.getD i.val 0 := by
        simp only [idx, mkLinearStaticIndex, hlt, ↓reduceDIte]
      change st.nodeStrOrig S (idx.strNode i).val = S[i.val]
      rw [hs_val]
      have hstr' := ((hsid _ hw_lt i.val).mp hw_sid).2
      have hi' : i.val < S'.length := hiso.length_eq.symm ▸ i.isLt
      rw [list_getD_eq S' i.val [] hi'] at hstr'
      rcases hrep_orig _ hw_lt with ⟨_, h1, _⟩ | ⟨j, hj, m, hm, h1, h2⟩
      · have := hS'_ne S'[i.val] (List.getElem_mem hi'); rw [← hstr', h1] at this; simp at this
      · rw [h2]
        have h3 := (charIso_take_eq_iff hiso hj i.isLt m S[i.val].length hm le_rfl).mp (by
          rw [← h1, hstr', ← hiso.getElem_length i.val i.isLt, List.take_length])
        simpa using h3
    comRoot := by
      change st.nodeStrOrig S (cr.trieOfCom.getD 0 0) = []
      rw [htoc0]; simp [LinTrieState.nodeStrOrig]
    comStr_inj := fun u₁ u₂ heq => by
      have hu₁ : u₁.val < cr.numCom := hidx_c ▸ u₁.isLt
      have hu₂ : u₂.val < cr.numCom := hidx_c ▸ u₂.isLt
      have ht₁ := (htoc_com u₁.val hu₁).1
      have ht₂ := (htoc_com u₂.val hu₂).1
      exact Fin.ext (htoc_inj u₁.val hu₁ u₂.val hu₂ ((heq_orig_iff _ ht₁ _ ht₂).mp heq))
    comStr_mem := fun u => by
      have hu : u.val < cr.numCom := hidx_c ▸ u.isLt
      exact (hisCom_orig_iff _ (htoc_com u.val hu).1).mpr (htoc_com u.val hu).2
    comStr_surj := fun w hw => by
      obtain ⟨v, hv, hvs⟩ := hsurj_orig w hw.isNode
      have hw' : IsComTrieNode S' (st.nodeStr S' v) := (hisCom_orig_iff v hv).mp (hvs ▸ hw)
      obtain ⟨u, hu, hus⟩ := htoc_surj _ hw'
      have ht := (htoc_com u hu).1
      refine ⟨⟨u, hidx_c.symm ▸ hu⟩, ?_⟩
      change st.nodeStrOrig S (cr.trieOfCom.getD u 0) = w
      rw [← hvs]
      exact (heq_orig_iff _ ht v hv).mpr hus
    comChildren_nodup := fun u => by
      have hu : u.val < cr.numCom := hidx_c ▸ u.isLt
      have hnd := hch_nd u.val hu
      have hpw : ∀ (xs : List ℕ), xs.Nodup →
          (xs.filterMap fun ch =>
            if h : ch < max cr.numCom 1 then
              some (⟨ch, h⟩ : Fin (max cr.numCom 1))
            else none).Nodup := by
        intro xs
        induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd'
          have hc := List.nodup_cons.mp hnd'
          by_cases ha : a < max cr.numCom 1
          · simp only [List.filterMap_cons, ha, ↓reduceDIte, List.nodup_cons]
            refine ⟨fun hmem => ?_, ih hc.2⟩
            rcases List.mem_filterMap.mp hmem with ⟨b, hb, hfb⟩
            by_cases hb_lt : b < max cr.numCom 1
            · simp only [hb_lt, ↓reduceDIte, Option.some.injEq] at hfb
              have : b = a := congrArg Fin.val hfb
              exact hc.1 (this ▸ hb)
            · simp only [hb_lt, ↓reduceDIte, reduceCtorEq] at hfb
          · simp only [List.filterMap_cons, ha, ↓reduceDIte]; exact ih hc.2
      exact hpw _ hnd
    comChildren_spec := fun u c => by
      have hu : u.val < cr.numCom := hidx_c ▸ u.isLt
      have hc : c.val < cr.numCom := hidx_c ▸ c.isLt
      have htu := (htoc_com u.val hu).1
      have htc := (htoc_com c.val hc).1
      have hmem_iff : c ∈ idx.comChildren u ↔ c.val ∈ cr.comChildren.getD u.val [] := by
        let c' : Fin (max cr.numCom 1) := c
        change c' ∈ List.filterMap (fun ch =>
          if h : ch < max cr.numCom 1 then some (⟨ch, h⟩ : Fin (max cr.numCom 1)) else none)
          (cr.comChildren.getD u.val []) ↔ c'.val ∈ cr.comChildren.getD u.val []
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨ch, hch, heq⟩
          by_cases hlt : ch < max cr.numCom 1
          · simp only [hlt, ↓reduceDIte, Option.some.injEq] at heq
            have : ch = c'.val := congrArg Fin.val heq
            rwa [← this]
          · simp only [hlt, ↓reduceDIte, reduceCtorEq] at heq
        · intro hcm
          refine ⟨c'.val, hcm, ?_⟩
          have hc_lt : c'.val < max cr.numCom 1 := c'.isLt
          simp only [hc_lt, ↓reduceDIte]
      rw [hmem_iff, hch_spec u.val hu c.val]
      simp only [hc, true_and]
      dsimp only [idx, mkLinearStaticIndex]
      rw [← hpref_orig_iff _ htu _ htc, show (st.nodeStr S' (cr.trieOfCom.getD u.val 0) ≠
          st.nodeStr S' (cr.trieOfCom.getD c.val 0)) ↔
          (st.nodeStrOrig S (cr.trieOfCom.getD u.val 0) ≠
          st.nodeStrOrig S (cr.trieOfCom.getD c.val 0)) from
          not_congr (heq_orig_iff _ htu _ htc).symm]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro hall w hw huw hwc
        obtain ⟨vw, hvw, hvws⟩ := hsurj_orig w hw.isNode
        have hres := hall (st.nodeStr S' vw) ((hisCom_orig_iff vw hvw).mp (hvws ▸ hw))
          ((hpref_orig_iff _ htu vw hvw).mp (hvws.symm ▸ huw))
          ((hpref_orig_iff vw hvw _ htc).mp (hvws.symm ▸ hwc))
        rcases hres with h1 | h2
        · left; rw [← hvws]; exact (heq_orig_iff vw hvw _ htu).mpr h1
        · right; rw [← hvws]; exact (heq_orig_iff vw hvw _ htc).mpr h2
      · intro hall w hw huw hwc
        obtain ⟨vw, hvw, hvws⟩ := hsurj w hw.isNode
        have hres := hall (st.nodeStrOrig S vw) ((hisCom_orig_iff vw hvw).mpr (hvws ▸ hw))
          ((hpref_orig_iff _ htu vw hvw).mpr (hvws.symm ▸ huw))
          ((hpref_orig_iff vw hvw _ htc).mpr (hvws.symm ▸ hwc))
        rcases hres with h1 | h2
        · left; rw [← hvws]; exact (heq_orig_iff vw hvw _ htu).mp h1
        · right; rw [← hvws]; exact (heq_orig_iff vw hvw _ htc).mp h2
    comId_spec := fun u j => by
      have hu : u.val < cr.numCom := hidx_c ▸ u.isLt
      have htu := (htoc_com u.val hu).1
      change (match st.strId.getD (cr.trieOfCom.getD u.val 0) none with
        | none => none
        | some i => if h : i < S.length then some ⟨i, h⟩ else none) = some j ↔
        st.nodeStrOrig S (cr.trieOfCom.getD u.val 0) = S[j.val]
      have hstr_eq : st.nodeStrOrig S (cr.trieOfCom.getD u.val 0) = S[j.val] ↔
          st.nodeStr S' (cr.trieOfCom.getD u.val 0) = S'.getD j.val [] := by
        have hj' : j.val < S'.length := hiso.length_eq.symm ▸ j.isLt
        rw [list_getD_eq S' j.val [] hj']
        obtain ⟨v, hv, hvs⟩ := hsurj S'[j.val] (isNode_of_mem (List.getElem_mem hj'))
        have hv_orig : st.nodeStrOrig S v = S[j.val] := by
          rcases hrep_orig v hv with ⟨_, h1, _⟩ | ⟨i, hi, m, hm, h1, h2⟩
          · have := hS'_ne S'[j.val] (List.getElem_mem hj'); rw [← hvs, h1] at this; simp at this
          · rw [h2]
            have h3 := (charIso_take_eq_iff hiso hi j.isLt m S[j.val].length hm le_rfl).mp (by
              rw [← h1, hvs, ← hiso.getElem_length j.val j.isLt, List.take_length])
            simpa using h3
        rw [← hv_orig, ← hvs]
        exact heq_orig_iff _ htu v hv
      rw [hstr_eq]
      cases hs : st.strId.getD (cr.trieOfCom.getD u.val 0) none with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro heq
        have := (hsid _ htu j.val).mpr ⟨hiso.length_eq.symm ▸ j.isLt, heq⟩
        rw [hs] at this; simp at this
      | some i =>
        obtain ⟨hi', heqi⟩ := (hsid _ htu i).mp hs
        have hi : i < S.length := hiso.length_eq ▸ hi'
        simp only [hi, ↓reduceDIte, Option.some.injEq]
        constructor
        · intro hfin; have : i = j.val := congrArg Fin.val hfin; subst this; exact heqi
        · intro heqj
          have hij : i = j.val := by
            have := (hsid _ htu j.val).mpr ⟨hiso.length_eq.symm ▸ j.isLt, heqj⟩
            rw [hs] at this; exact Option.some.inj this
          exact Fin.ext hij
    desNode_spec := fun v => by
      have hv : v.val < st.numNodes := hidx_t ▸ v.isLt
      obtain ⟨hd_lt, hd_eq⟩ := hdes_spec v.val hv
      have hlt : cr.desArr.getD v.val 0 < max cr.numCom 1 := by rw [hmax_c]; exact hd_lt
      have hd_val : (idx.desNode v).val = cr.desArr.getD v.val 0 := by
        simp only [idx, mkLinearStaticIndex, hlt, ↓reduceDIte]
      change st.nodeStrOrig S (cr.trieOfCom.getD (idx.desNode v).val 0) =
        des S (st.nodeStrOrig S v.val)
      rw [hd_val]
      have htd := (htoc_com _ hd_lt).1
      refine eq_des ((hisCom_orig_iff _ htd).mpr (htoc_com _ hd_lt).2)
        ((hpref_orig_iff v.val hv _ htd).mpr (hd_eq ▸ prefix_des
          ((hmem v.val hv).elim (fun h0 => h0 ▸ isNode_nil S') id))) fun w hw hvw => ?_
      obtain ⟨vw, hvw_lt, hvws⟩ := hsurj_orig w hw.isNode
      have hw' : IsComTrieNode S' (st.nodeStr S' vw) := (hisCom_orig_iff vw hvw_lt).mp (hvws ▸ hw)
      have hpref' := (hpref_orig_iff v.val hv vw hvw_lt).mp (hvws.symm ▸ hvw)
      have hdes_p := des_prefix_of_comTrie hw' hpref'
      rw [← hvws, hlen_orig _ htd, hlen_orig vw hvw_lt, hd_eq]
      exact hdes_p.length_le
  }

/-- **Theorem 1 (`theo:AC_const`, integer alphabet, `main.tex:448–456`)**:
For any valid string set `S` over an integer alphabet of polynomial size `σ ≤ (‖𝒮‖ + 1)^c`,
`buildLinearStaticIndex S c` builds a valid `StaticAPSPIndex` (containing `AC(𝒮)`, `ComTrie(𝒮)`,
and `des`) with `O(n)` space (`≤ 10 * n + 6`) in `O((c + 1) * n)` elementary RAM operations
(`≤ (4 * c + 676) * n + 4 * c + 21`; linear `O(n)` for any fixed exponent `c`). -/
theorem theo_AC_const_integer {σ : ℕ} {S : List (List (Fin σ))} (c : ℕ)
    (hvalid : IsValidStringSet S) (hσ : σ ≤ (totalLen S + 1) ^ c) :
    let (idx, cost) := buildLinearStaticIndex S c
    idx.Valid ∧
    idx.space ≤ 10 * totalLen S + 6 ∧
    cost ≤ (4 * c + 676) * totalLen S + 4 * c + 21 := by
  have hred := reduceAlphabet_spec S c hσ
  rcases hred_eq : reduceAlphabet S c with ⟨S', cRed⟩
  rw [hred_eq] at hred
  obtain ⟨hiso, hS'_bd, hcRed⟩ := hred
  have hS'_tl : totalLen S' = totalLen S := charIso_totalLen_eq hiso
  have hS'_nd : S'.Nodup := (charIso_nodup_iff hiso).mpr hvalid.1
  have hS'_ne : ∀ s ∈ S', 0 < s.length := by
    intro s hs
    rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
    have hi' : i < S.length := hiso.length_eq ▸ hi
    rw [hiso.getElem_length i hi']
    exact List.length_pos_of_ne_nil (hvalid.2 S[i] (List.getElem_mem hi'))
  have hS'_pos : ∀ s ∈ S', ∀ a ∈ s, 1 ≤ a := fun s hs a ha => (hS'_bd s hs a ha).1
  have hS'_max : ∀ s ∈ S', ∀ a ∈ s, a ≤ totalLen S := fun s hs a ha => (hS'_bd s hs a ha).2
  have hsort := sortStringsLinear_spec S' (totalLen S) hS'_nd hS'_pos hS'_max
  rcases hsort_eq : sortStringsLinear S' (totalLen S) with ⟨ord, cSort⟩
  rw [hsort_eq] at hsort
  obtain ⟨hord_perm, hord_lex, hcSort⟩ := hsort
  have hst := buildLinearTrie_spec S' ord hS'_ne hord_perm hord_lex
  generalize hst_def : buildLinearTrie S' ord = st at hst ⊢
  obtain ⟨hnum_pos, _, _, _, _, _, _, _, hroot0, hrep_v, hdep_eq, hmem, hsurj, hinj, _, _, _,
    hsid, _, hst_cost⟩ := hst
  have hcr := buildLinearComTrie_spec S' ord hS'_ne hord_perm hord_lex
  dsimp only at hcr
  rw [hst_def] at hcr
  have hcr_cost : (buildLinearComTrie st).cost = 3 * st.numNodes := buildLinearComTrie_cost st
  generalize hcr_def : buildLinearComTrie st = cr at hcr hcr_cost ⊢
  obtain ⟨hnumCom_pos, _, _, _, _, htoc0, htoc_com, htoc_inj, htoc_surj, hch_nd, hch_spec,
    hdes_spec⟩ := hcr
  have hfl := computeLinearFlinks_spec S' (totalLen S) ord hS'_ne hS'_pos hS'_max hord_perm hord_lex
  rw [hst_def] at hfl
  rcases hfl_eq : computeLinearFlinks S' (totalLen S) st with ⟨fl, cFl⟩
  dsimp only at hfl
  rw [hfl_eq] at hfl
  obtain ⟨_, hfl_spec, hcFl⟩ := hfl
  simp only [buildLinearStaticIndex, hred_eq, hsort_eq, hst_def, hcr_def, hfl_eq]
  have hstrNode_spec := buildStrNodeArr_spec st S.length
    (fun u hu v hv i h1 h2 => by
      have h1' := ((hsid u hu i).mp h1).2
      have h2' := ((hsid v hv i).mp h2).2
      exact hinj u hu v hv (h1'.trans h2'.symm))
    (fun i hi => by
      have hi' : i < S'.length := hiso.length_eq.symm ▸ hi
      obtain ⟨v, hv, hvs⟩ := hsurj S'[i] (isNode_of_mem (List.getElem_mem hi'))
      exact ⟨v, hv, (hsid v hv i).mpr ⟨hi', by rwa [list_getD_eq S' i [] hi']⟩⟩)
  -- Transfer lemmas between `st.nodeStr S'` and `st.nodeStrOrig S` via `hiso`.
  have hrep_orig : ∀ v < st.numNodes,
      (v = 0 ∧ st.nodeStr S' v = [] ∧ st.nodeStrOrig S v = []) ∨
      (∃ (i : ℕ) (hi : i < S.length) (m : ℕ) (_hm : m ≤ S[i].length),
        st.nodeStr S' v = (S'[i]'(hiso.length_eq ▸ hi)).take m ∧
        st.nodeStrOrig S v = S[i].take m) := by
    intro v hv
    by_cases hv0 : v = 0
    · left; exact ⟨hv0, hv0 ▸ hroot0, by simp [LinTrieState.nodeStrOrig, hv0]⟩
    · right
      obtain ⟨hi', hm1, hm2⟩ := hrep_v v (by omega) hv
      have hi : (st.rep.getD v (0, 0)).1 < S.length := hiso.length_eq ▸ hi'
      have hml : (st.rep.getD v (0, 0)).2 ≤ S[(st.rep.getD v (0, 0)).1].length := by
        rw [list_getD_eq S' _ [] hi'] at hm2
        rwa [← hiso.getElem_length _ hi]
      refine ⟨(st.rep.getD v (0, 0)).1, hi, (st.rep.getD v (0, 0)).2, hml, ?_, ?_⟩
      · rw [st.nodeStr_of_ne_zero S' hv0, list_getD_eq S' _ [] hi']
      · unfold LinTrieState.nodeStrOrig
        simp only [hv0, ↓reduceIte, list_getD_eq S _ [] hi]
  have hlen_orig : ∀ v < st.numNodes,
      (st.nodeStrOrig S v).length = (st.nodeStr S' v).length := by
    intro v hv
    rcases hrep_orig v hv with ⟨_, h1, h2⟩ | ⟨i, hi, m, _, h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2, hiso.getElem_length i hi]
  have heq_orig_iff : ∀ u < st.numNodes, ∀ v < st.numNodes,
      st.nodeStrOrig S u = st.nodeStrOrig S v ↔ st.nodeStr S' u = st.nodeStr S' v := by
    intro u hu v hv
    rcases hrep_orig u hu with ⟨_, hu1, hu2⟩ | ⟨i, hi, m₁, hm₁, hu1, hu2⟩ <;>
      rcases hrep_orig v hv with ⟨_, hv1, hv2⟩ | ⟨j, hj, m₂, hm₂, hv1, hv2⟩
    · simp [hu1, hu2, hv1, hv2]
    · rw [hu1, hu2, hv1, hv2]
      constructor <;> intro h
      · have hm0 : m₂ = 0 := by
          have hl := congrArg List.length h
          simp [Nat.min_eq_left hm₂] at hl
          exact hl.symm
        subst hm0; simp
      · have hm0 : m₂ = 0 := by
          have hl := congrArg List.length h
          simp [hiso.getElem_length j hj, Nat.min_eq_left hm₂] at hl
          exact hl.symm
        subst hm0; simp
    · rw [hu1, hu2, hv1, hv2]
      constructor <;> intro h
      · have hm0 : m₁ = 0 := by
          have hl := congrArg List.length h
          rw [List.length_take, List.length_nil, Nat.min_eq_left hm₁] at hl
          exact hl
        subst hm0; simp
      · have hm0 : m₁ = 0 := by
          have hl := congrArg List.length h
          rw [List.length_take, List.length_nil, hiso.getElem_length i hi,
            Nat.min_eq_left hm₁] at hl
          exact hl
        subst hm0; simp
    · rw [hu1, hu2, hv1, hv2]
      exact (charIso_take_eq_iff hiso hi hj m₁ m₂ hm₁ hm₂).symm
  have hpref_orig_iff : ∀ u < st.numNodes, ∀ v < st.numNodes,
      st.nodeStrOrig S u <+: st.nodeStrOrig S v ↔ st.nodeStr S' u <+: st.nodeStr S' v := by
    intro u hu v hv
    have hpref_take : ∀ {γ : Type} (a b : List γ),
        a <+: b ↔ a.length ≤ b.length ∧ b.take a.length = a := by
      intro γ a b
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨by simp, List.take_left⟩
      · rintro ⟨_, htake⟩
        exact ⟨b.drop a.length, by
          calc
            a ++ b.drop a.length = b.take a.length ++ b.drop a.length := by rw [htake]
            _ = b := List.take_append_drop _ _⟩
    rw [hpref_take (st.nodeStrOrig S u), hpref_take (st.nodeStr S' u),
      hlen_orig u hu, hlen_orig v hv]
    refine and_congr_right fun hle => ?_
    rcases hrep_orig u hu with ⟨_, hu1, hu2⟩ | ⟨i, hi, m₁, hm₁, hu1, hu2⟩
    · simp [hu1, hu2]
    · rcases hrep_orig v hv with ⟨_, hv1, hv2⟩ | ⟨j, hj, m₂, hm₂, hv1, hv2⟩
      · simp only [hv1, hv2, List.length_nil] at hle ⊢
        have hm0 : (st.nodeStr S' u).length = 0 := by omega
        have h1 : st.nodeStr S' u = [] := List.eq_nil_of_length_eq_zero hm0
        have h2 : st.nodeStrOrig S u = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hlen_orig u hu]; exact hm0)
        simp [h1, h2]
      · have hlen_u : (st.nodeStr S' u).length = m₁ := by
          rw [hu1, List.length_take, hiso.getElem_length i hi, Nat.min_eq_left hm₁]
        have hlen_v : (st.nodeStr S' v).length = m₂ := by
          rw [hv1, List.length_take, hiso.getElem_length j hj, Nat.min_eq_left hm₂]
        rw [hlen_u, hu1, hu2, hv1, hv2, List.take_take, List.take_take,
          Nat.min_eq_left (by omega : m₁ ≤ m₂)]
        exact (charIso_take_eq_iff hiso hj hi m₁ m₁ (by omega) hm₁).symm
  have hsuff_orig_iff : ∀ u < st.numNodes, ∀ v < st.numNodes,
      st.nodeStrOrig S u <:+ st.nodeStrOrig S v ↔ st.nodeStr S' u <:+ st.nodeStr S' v := by
    intro u hu v hv
    rcases hrep_orig u hu with ⟨_, hu1, hu2⟩ | ⟨i, hi, m₁, hm₁, hu1, hu2⟩
    · simp [hu1, hu2]
    · rcases hrep_orig v hv with ⟨_, hv1, hv2⟩ | ⟨j, hj, m₂, hm₂, hv1, hv2⟩
      · rw [hu1, hu2, hv1, hv2]
        simp only [List.suffix_nil, List.take_eq_nil_iff]
        have h1 := hvalid.2 S[i] (List.getElem_mem hi)
        have h2 : S'[i]'(hiso.length_eq ▸ hi) ≠ [] :=
          List.ne_nil_of_length_pos
            (by rw [hiso.getElem_length i hi]; exact List.length_pos_of_ne_nil h1)
        simp [h1, h2]
      · rw [hu1, hu2, hv1, hv2]
        exact (charIso_take_suffix_iff hiso hi hj m₁ m₂ hm₁ hm₂).symm
  have hmem_orig : ∀ v < st.numNodes, IsNode S (st.nodeStrOrig S v) := by
    intro v hv
    rcases hrep_orig v hv with ⟨_, _, h2⟩ | ⟨i, hi, m, _, _, h2⟩
    · rw [h2]; exact isNode_nil S
    · rw [h2]; exact isNode_take (List.getElem_mem hi) m
  have hsurj_orig : ∀ w, IsNode S w → ∃ v < st.numNodes, st.nodeStrOrig S v = w := by
    intro w hw
    rcases hw with rfl | ⟨s, hs, hpref⟩
    · exact ⟨0, hnum_pos, by simp [LinTrieState.nodeStrOrig]⟩
    · rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
      have hi' : i < S'.length := hiso.length_eq.symm ▸ hi
      have hm_le : w.length ≤ S[i].length := hpref.length_le
      have htake_w : S[i].take w.length = w := by
        rcases hpref with ⟨t, ht⟩; rw [← ht, List.take_left]
      obtain ⟨v, hv, hvs⟩ :=
        hsurj (S'[i].take w.length) (isNode_take (List.getElem_mem hi') w.length)
      refine ⟨v, hv, ?_⟩
      rcases hrep_orig v hv with ⟨_, h1, h2⟩ | ⟨j, hj, m, hm, h1, h2⟩
      · have hlen0 : w.length = 0 := by
          have := congrArg List.length (h1.symm.trans hvs)
          rw [List.length_nil, List.length_take, hiso.getElem_length i hi,
            Nat.min_eq_left hm_le] at this
          exact this.symm
        rw [h2, (List.eq_nil_of_length_eq_zero hlen0).symm]
      · rw [h2, ← htake_w]
        exact (charIso_take_eq_iff hiso hj hi m w.length hm hm_le).mp (h1.symm.trans hvs)
  have hisCom_orig_iff : ∀ v < st.numNodes,
      IsComTrieNode S (st.nodeStrOrig S v) ↔ IsComTrieNode S' (st.nodeStr S' v) := by
    intro v hv
    rw [isComTrieNode_iff, isComTrieNode_iff]
    have hmem_S : st.nodeStrOrig S v ∈ S ↔ st.nodeStr S' v ∈ S' := by
      constructor
      · intro hs
        rcases List.mem_iff_getElem.mp hs with ⟨i, hi, hget⟩
        have hi' : i < S'.length := hiso.length_eq.symm ▸ hi
        obtain ⟨u, hu, hus⟩ := hsurj S'[i] (isNode_of_mem (List.getElem_mem hi'))
        have hu_orig : st.nodeStrOrig S u = S[i] := by
          rcases hrep_orig u hu with ⟨_, h1, _⟩ | ⟨j, hj, m, hm, h1, h2⟩
          · have := hS'_ne S'[i] (List.getElem_mem hi'); rw [← hus, h1] at this; simp at this
          · rw [h2]
            have h3 := (charIso_take_eq_iff hiso hj hi m S[i].length hm le_rfl).mp (by
              rw [← h1, hus, ← hiso.getElem_length i hi, List.take_length])
            simpa using h3
        have huv := (heq_orig_iff v hv u hu).mp (hget.symm.trans hu_orig.symm)
        rw [huv, hus]; exact List.getElem_mem hi'
      · intro hs
        rcases List.mem_iff_getElem.mp hs with ⟨i, hi', hget⟩
        have hi : i < S.length := hiso.length_eq ▸ hi'
        obtain ⟨u, hu, hus⟩ := hsurj S'[i] (isNode_of_mem (List.getElem_mem hi'))
        have hu_orig : st.nodeStrOrig S u = S[i] := by
          rcases hrep_orig u hu with ⟨_, h1, _⟩ | ⟨j, hj, m, hm, h1, h2⟩
          · have := hS'_ne S'[i] (List.getElem_mem hi'); rw [← hus, h1] at this; simp at this
          · rw [h2]
            have h3 := (charIso_take_eq_iff hiso hj hi m S[i].length hm le_rfl).mp (by
              rw [← h1, hus, ← hiso.getElem_length i hi, List.take_length])
            simpa using h3
        have huv := (heq_orig_iff v hv u hu).mpr (hget.symm.trans hus.symm)
        rw [huv, hu_orig]; exact List.getElem_mem hi
    have hbr_iff :
        IsTrieBranching S (st.nodeStrOrig S v) ↔ IsTrieBranching S' (st.nodeStr S' v) := by
      rw [isTrieBranching_iff, isTrieBranching_iff]
      constructor
      · rintro ⟨a₁, a₂, hne, h1, h2⟩
        obtain ⟨c₁, hc₁, hc₁s⟩ := hsurj_orig _ h1
        obtain ⟨c₂, hc₂, hc₂s⟩ := hsurj_orig _ h2
        have hp₁ : st.nodeStr S' v <+: st.nodeStr S' c₁ :=
          (hpref_orig_iff v hv c₁ hc₁).mp (hc₁s ▸ List.prefix_append _ _)
        have hp₂ : st.nodeStr S' v <+: st.nodeStr S' c₂ :=
          (hpref_orig_iff v hv c₂ hc₂).mp (hc₂s ▸ List.prefix_append _ _)
        have hl₁ : (st.nodeStr S' c₁).length = (st.nodeStr S' v).length + 1 := by
          rw [← hlen_orig c₁ hc₁, ← hlen_orig v hv, hc₁s]; simp
        have hl₂ : (st.nodeStr S' c₂).length = (st.nodeStr S' v).length + 1 := by
          rw [← hlen_orig c₂ hc₂, ← hlen_orig v hv, hc₂s]; simp
        rcases hp₁ with ⟨t₁, ht₁⟩
        rcases hp₂ with ⟨t₂, ht₂⟩
        have ht₁_len : t₁.length = 1 := by have := congrArg List.length ht₁; simp at this; omega
        have ht₂_len : t₂.length = 1 := by have := congrArg List.length ht₂; simp at this; omega
        rcases List.length_eq_one_iff.mp ht₁_len with ⟨b₁, rfl⟩
        rcases List.length_eq_one_iff.mp ht₂_len with ⟨b₂, rfl⟩
        refine ⟨b₁, b₂, fun hb => hne ?_,
          ht₁ ▸ (hmem c₁ hc₁).elim (fun h0 => h0 ▸ isNode_nil S') id,
          ht₂ ▸ (hmem c₂ hc₂).elim (fun h0 => h0 ▸ isNode_nil S') id⟩
        have hc_eq : st.nodeStrOrig S c₁ = st.nodeStrOrig S c₂ :=
          (heq_orig_iff c₁ hc₁ c₂ hc₂).mpr (ht₁.symm.trans (hb ▸ ht₂))
        rw [hc₁s, hc₂s] at hc_eq
        exact List.singleton_inj.mp (List.append_cancel_left hc_eq)
      · rintro ⟨b₁, b₂, hne, h1, h2⟩
        obtain ⟨c₁, hc₁, hc₁s⟩ := hsurj _ h1
        obtain ⟨c₂, hc₂, hc₂s⟩ := hsurj _ h2
        have hp₁ : st.nodeStrOrig S v <+: st.nodeStrOrig S c₁ :=
          (hpref_orig_iff v hv c₁ hc₁).mpr (hc₁s ▸ List.prefix_append _ _)
        have hp₂ : st.nodeStrOrig S v <+: st.nodeStrOrig S c₂ :=
          (hpref_orig_iff v hv c₂ hc₂).mpr (hc₂s ▸ List.prefix_append _ _)
        have hl₁ : (st.nodeStrOrig S c₁).length = (st.nodeStrOrig S v).length + 1 := by
          rw [hlen_orig c₁ hc₁, hlen_orig v hv, hc₁s]; simp
        have hl₂ : (st.nodeStrOrig S c₂).length = (st.nodeStrOrig S v).length + 1 := by
          rw [hlen_orig c₂ hc₂, hlen_orig v hv, hc₂s]; simp
        rcases hp₁ with ⟨t₁, ht₁⟩
        rcases hp₂ with ⟨t₂, ht₂⟩
        have ht₁_len : t₁.length = 1 := by have := congrArg List.length ht₁; simp at this; omega
        have ht₂_len : t₂.length = 1 := by have := congrArg List.length ht₂; simp at this; omega
        rcases List.length_eq_one_iff.mp ht₁_len with ⟨a₁, rfl⟩
        rcases List.length_eq_one_iff.mp ht₂_len with ⟨a₂, rfl⟩
        refine ⟨a₁, a₂, fun ha => hne ?_, ht₁ ▸ hmem_orig c₁ hc₁, ht₂ ▸ hmem_orig c₂ hc₂⟩
        have hc_eq : st.nodeStr S' c₁ = st.nodeStr S' c₂ :=
          (heq_orig_iff c₁ hc₁ c₂ hc₂).mp (ht₁.symm.trans (ha ▸ ht₂))
        rw [hc₁s, hc₂s] at hc_eq
        exact List.singleton_inj.mp (List.append_cancel_left hc_eq)
    have hnil_iff : st.nodeStrOrig S v = [] ↔ st.nodeStr S' v = [] := by
      rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hlen_orig v hv]
    constructor
    · rintro (h0 | hs | hb)
      · exact Or.inl (hnil_iff.mp h0)
      · exact Or.inr (Or.inl (hmem_S.mp hs))
      · exact Or.inr (Or.inr (hbr_iff.mp hb))
    · rintro (h0 | hs | hb)
      · exact Or.inl (hnil_iff.mpr h0)
      · exact Or.inr (Or.inl (hmem_S.mpr hs))
      · exact Or.inr (Or.inr (hbr_iff.mpr hb))
  -- Construct `StaticAPSPIndex.Valid` via `mkLinearStaticIndex_valid`.
  have hV : (mkLinearStaticIndex S st cr fl (buildStrNodeArr st S.length)).Valid :=
    mkLinearStaticIndex_valid S S' hiso hS'_ne st cr fl (buildStrNodeArr st S.length)
      hnum_pos hnumCom_pos hdep_eq hmem hsurj hinj hsid htoc0 htoc_com htoc_inj htoc_surj
      hch_nd hch_spec hdes_spec hfl_spec hstrNode_spec hrep_orig hlen_orig heq_orig_iff
      hpref_orig_iff hsuff_orig_iff hmem_orig hsurj_orig hisCom_orig_iff
  have hspace := hV.space_le hvalid.2
  have hnum_le := hV.numTrieNodes_le
  have hk_le := length_le_totalLen_of_nonempty hvalid.2
  refine ⟨hV, hspace, ?_⟩
  have hst_num : st.numNodes ≤ totalLen S + 1 := by
    change max st.numNodes 1 ≤ totalLen S + 1 at hnum_le; omega
  rw [hS'_tl, hiso.length_eq] at hcSort hst_cost hcFl
  nlinarith

/-- **Theorem 4 (`theo:static`, integer alphabet, `main.tex:663–671`)**:
For any valid static set `S` of `k` strings of total length `n = ‖𝒮‖` over a polynomial integer
alphabet `σ ≤ (n + 1)^c`, building `AC(𝒮)` + `ComTrie(𝒮)` + `des` via `buildLinearStaticIndex`
and running Algorithm 1 solves static-APSP with `O(n)` working space and exact total operation
count `≤ (4 * c + 691) * n + 4 * k² + 4 * c + 21` (`O(n + k²)` for any fixed `c`). -/
theorem theo_static_integer {σ : ℕ} {S : List (List (Fin σ))} (c : ℕ)
    (hvalid : IsValidStringSet S) (hσ : σ ≤ (totalLen S + 1) ^ c) :
    let (idx, buildCost) := buildLinearStaticIndex S c
    let (output, queryCost) := staticAPSPAlgorithm idx 0
    output = staticAPSP S ∧
    idx.space ≤ 10 * totalLen S + 6 ∧
    buildCost + queryCost ≤
      (4 * c + 691) * totalLen S + 4 * (S.length * S.length) + 4 * c + 21 := by
  have hAC := theo_AC_const_integer c hvalid hσ
  rcases hbi : buildLinearStaticIndex S c with ⟨idx, buildCost⟩
  rw [hbi] at hAC
  obtain ⟨hV, hspace, hbc⟩ := hAC
  refine ⟨staticAPSPAlgorithm_zero_output_eq hV, hspace, ?_⟩
  have hqc := staticAPSPAlgorithm_zero_cost_le hV hvalid.2
  nlinarith

/-- **Corollary 1 (`coro:static_length`, integer alphabet, `main.tex:705–713`)**:
For any valid static set `S` of `k` strings of total length `n = ‖𝒮‖` over a polynomial integer
alphabet `σ ≤ (n + 1)^c`, the *same* `O(n)`-space preprocessed index `idx` built once in
`O((c + 1) * n)` time can be reused for **every** length threshold `ℓ ≥ 0`, computing
`ℒ_𝒮^{≥ ℓ}` in total time `≤ (4 * c + 691) * n + 4 * |ℒ_𝒮^{≥ ℓ}| + 4 * c + 21`
(`O(n + |ℒ_𝒮^{≥ ℓ}|)` for any fixed `c`). -/
theorem coro_static_length_integer {σ : ℕ} {S : List (List (Fin σ))} (c : ℕ)
    (hvalid : IsValidStringSet S) (hσ : σ ≤ (totalLen S + 1) ^ c) :
    let (idx, buildCost) := buildLinearStaticIndex S c
    idx.space ≤ 10 * totalLen S + 6 ∧
    ∀ ℓ : ℕ,
      let (output, queryCost) := staticAPSPAlgorithm idx ℓ
      output = staticAPSPLengthBounded S ℓ ∧
      buildCost + queryCost ≤
        (4 * c + 691) * totalLen S + 4 * (staticAPSPLengthBounded S ℓ).card + 4 * c + 21 := by
  have hAC := theo_AC_const_integer c hvalid hσ
  rcases hbi : buildLinearStaticIndex S c with ⟨idx, buildCost⟩
  rw [hbi] at hAC
  obtain ⟨hV, hspace, hbc⟩ := hAC
  refine ⟨hspace, fun ℓ => ⟨staticAPSPAlgorithm_output_eq hV ℓ, ?_⟩⟩
  have hqc := staticAPSPAlgorithm_cost_le hV hvalid.2 ℓ
  nlinarith

end IntegerAlphabetTheorems

end Papers.arxiv_2407_17814
