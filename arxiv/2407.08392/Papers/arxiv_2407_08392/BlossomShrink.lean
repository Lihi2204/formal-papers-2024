module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.BlossomChain
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' `O(N²)` Blossom Shrink Operation (`arXiv:2407.08392`)

Implements `shrinkOp`, which contracts an odd alternating cycle formed by a tight cross-blossom
`Outer`–`Outer` edge `(u, v)` sharing a tree root into a single `Outer` blossom with dual `0`,
removing internal cycle matching edges while preserving `BlossomInv` and `unmatchedCount` and
strictly decreasing `st.potential`.

## Main definitions

* `Papers.arxiv_2407_08392.shrinkOp`: `O(N²)` blossom-shrink operation in `TimeM ℕ`.

## Main results

* `shrinkOp_spec`: preserves `BlossomInv`, preserves `unmatchedCount`, and strictly decreases
  `st.potential`.
* `shrinkOp_time_le`: runs in `≤ 5 * (N * N) + 10 * N` ticks.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.VertexCover

/-! ### `O(N²)` Blossom Shrink (`shrinkOp`) -/

/-- Build the cycle link edges along `tu`, `(u, v)`, and reversed `tv`, in `tu.length + tv.length`
ticks. -/
private def buildShrinkLinks {N : ℕ} [NeZero N]
    (parent : Fin N → Option (Fin N × Fin N)) (u v : Fin N)
    (tu tv : List (Fin N)) : TimeM ℕ (List (Fin N × Fin N)) := do
  let _ ← TimeM.tick (tu.length + tv.length)
  let lu := tu.map fun x => (parent x).getD (0, 0)
  let lv := tv.reverse.map fun x =>
    let e := (parent x).getD (0, 0)
    (e.2, e.1)
  pure (lu ++ (u, v) :: lv)

/-- `O(N²)` blossom shrink operation given a tight cross-blossom `Outer`–`Outer` edge `(u, v)`
whose alternating-tree chains share a root. -/
def shrinkOp {N : ℕ} [NeZero N] (st : BlossomState N) (u v : Fin N) :
    TimeM ℕ (BlossomState N) := do
  let owner ← computeOwner st.tops
  let ch_u ← traceChain st owner (owner u)
  let ch_v ← traceChain st owner (owner v)
  let k ← commonPrefixLen ch_u ch_v
  let lca := ch_u.getD (k - 1) 0
  let tu := ch_u.drop k
  let tv := ch_v.drop k
  let cycTail := tu ++ tv.reverse
  let cycBases := lca :: cycTail
  let subs ← lookupBlossoms cycBases st.tops
  let links ← buildShrinkLinks st.parent u v tu tv
  let Bnew := Blossom.node 0 subs links
  let restTops ← filterOutBases cycBases st.tops
  let topMatches' ← filterOutMatches cycTail st.topMatches
  let lbl' ← fillVerts Bnew.verts .outer st.label
  pure { st with
    tops := Bnew :: restTops
    topMatches := topMatches'
    label := lbl' }

private theorem sublist_endpoints_of_sublist {α : Type*} {M₁ M₂ : List (α × α)}
    (h : M₁.Sublist M₂) : (endpoints M₁).Sublist (endpoints M₂) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons _ _ ih => simp only [endpoints]; exact List.Sublist.cons _ (List.Sublist.cons _ ih)
  | cons_cons _ _ ih =>
    simp only [endpoints]; exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ ih)

/-- Combined correctness and `O(N²)` complexity theorem for `shrinkOp`. -/
theorem shrinkOp_spec_and_time {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ a b, w a b = w b a) {st : BlossomState N} (h : BlossomInv w st)
    {u v : Fin N} {Bu Bv : Blossom N}
    (hBu : Bu ∈ st.tops) (hBv : Bv ∈ st.tops) (hne : Bu ≠ Bv)
    (hu : u ∈ Bu.verts) (hv : v ∈ Bv.verts)
    (hBu_out : st.label Bu.base = .outer) (hBv_out : st.label Bv.base = .outer)
    (htight : dualLHS st.y st.allOddSets u v = w u v)
    (hsame :
      let own := (computeOwner st.tops).ret
      let chu := (traceChain st own Bu.base).ret
      let chv := (traceChain st own Bv.base).ret
      ∀ (h1 : 0 < chu.length) (h2 : 0 < chv.length), chu[0]'h1 = chv[0]'h2) :
    let st' := (shrinkOp st u v).ret
    BlossomInv w st' ∧
    st'.potential < st.potential ∧
    st'.unmatchedCount = st.unmatchedCount ∧
    (shrinkOp st u v).time ≤ 5 * (N * N) + 10 * N := by
  set own := (computeOwner st.tops).ret with hown_def
  have hown_all : ∀ B ∈ st.tops, ∀ x ∈ B.verts, own x = B.base :=
    fun B hB x hx => computeOwner_apply h hB hx
  have hown_u : own u = Bu.base := hown_all Bu hBu u hu
  have hown_v : own v = Bv.base := hown_all Bv hBv v hv
  set chu := (traceChain st own Bu.base).ret with hchu_def
  set chv := (traceChain st own Bv.base).ret with hchv_def
  have hcu : ChainSpec w st Bu.base chu := traceChain_spec h hown_all hBu hBu_out
  have hcv : ChainSpec w st Bv.base chv := traceChain_spec h hown_all hBv hBv_out
  have hroot_eq : chu[0]'(List.length_pos_of_ne_nil hcu.nonempty) =
      chv[0]'(List.length_pos_of_ne_nil hcv.nonempty) :=
    hsame (List.length_pos_of_ne_nil hcu.nonempty) (List.length_pos_of_ne_nil hcv.nonempty)
  obtain ⟨hk_pos, hk_le1, hk_le2, hL_ev, hpre_eq, htail_disj⟩ :=
    lca_even_and_disjoint h hcu hcv hroot_eq
  set k := (commonPrefixLen chu chv).ret with hk_def
  set L := k - 1 with hL_def
  have hL_lt1 : L < chu.length := by omega
  have hL_lt2 : L < chv.length := by omega
  set lca := chu[L]'hL_lt1 with hlca_def
  have hlca_getD : chu.getD L 0 = lca := by simp [List.getD, hL_lt1, hlca_def]
  have hlca_eq2 : chv[L]'hL_lt2 = lca := (hpre_eq L hL_lt1 hL_lt2 (by omega)).symm
  set tu := chu.drop k with htu_def
  set tv := chv.drop k with htv_def
  set cycTail := tu ++ tv.reverse with hcycTail_def
  set cycBases := lca :: cycTail with hcycBases_def
  have htu_even : Even tu.length := by
    obtain ⟨m, hm⟩ := hcu.odd_len
    refine ⟨(chu.length - k) / 2, ?_⟩
    rw [htu_def, List.length_drop]; omega
  have htv_even : Even tv.length := by
    obtain ⟨m, hm⟩ := hcv.odd_len
    refine ⟨(chv.length - k) / 2, ?_⟩
    rw [htv_def, List.length_drop]; omega
  obtain ⟨a, ha⟩ := htu_even
  obtain ⟨b, hb⟩ := htv_even
  have htu_len : tu.length = 2 * a := by omega
  have htv_len : tv.length = 2 * b := by omega
  have hchu_len : chu.length = L + 1 + 2 * a := by
    have := htu_len; rw [htu_def, List.length_drop] at this; omega
  have hchv_len : chv.length = L + 1 + 2 * b := by
    have := htv_len; rw [htv_def, List.length_drop] at this; omega
  have hcycTail_len : cycTail.length = 2 * a + 2 * b := by
    simp only [hcycTail_def, List.length_append, List.length_reverse, htu_len, htv_len]
  have hab_pos : 1 ≤ a + b := by
    by_contra h0
    have ha0 : tu.length = 0 := by omega
    have hb0 : tv.length = 0 := by omega
    rw [htu_def, List.length_drop] at ha0
    rw [htv_def, List.length_drop] at hb0
    have hbu_eq : Bu.base = lca := by
      have := hcu.last_eq
      have hidx : chu.length - 1 = L := by omega
      simpa only [hidx] using this.symm
    have hbv_eq : Bv.base = lca := by
      have := hcv.last_eq
      have hidx : chv.length - 1 = L := by omega
      simpa only [hidx, hlca_eq2] using this.symm
    exact hne (h.eq_of_base_eq hBu hBv (hbu_eq.trans hbv_eq.symm))
  have hK_len : cycBases.length = 1 + 2 * a + 2 * b := by
    simp only [hcycBases_def, hcycTail_def, List.length_cons, List.length_append,
      List.length_reverse, htu_len, htv_len]
    omega
  -- Membership and Nodup of cycBases
  have hcyc_mem_tops : ∀ x ∈ cycBases, ∃ B ∈ st.tops, B.base = x := by
    intro x hx
    simp only [hcycBases_def, hcycTail_def, List.mem_cons, List.mem_append, List.mem_reverse] at hx
    rcases hx with rfl | hxu | hxv
    · exact hcu.mem_tops L hL_lt1
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxu
      simp only [htu_def, List.length_drop, List.getElem_drop] at hi ⊢
      exact hcu.mem_tops (k + i) (by omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxv
      simp only [htv_def, List.length_drop, List.getElem_drop] at hi ⊢
      exact hcv.mem_tops (k + i) (by omega)
  have hcycTail_nodup : cycTail.Nodup := by
    rw [hcycTail_def, List.nodup_append]
    refine ⟨hcu.nodup.drop, List.nodup_reverse.mpr hcv.nodup.drop, ?_⟩
    intro x hxu y hyv hEq
    subst hEq
    exact htail_disj x hxu (List.mem_reverse.mp hyv)
  have hlca_not_tail : lca ∉ cycTail := by
    simp only [hcycTail_def, List.mem_append, List.mem_reverse]
    rintro (hxu | hxv)
    · obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hxu
      simp only [htu_def, List.length_drop, List.getElem_drop] at hi hEq
      have hlt := hcu.depth_lt_of_lt (i := L) (j := k + i) (by omega) (by omega)
      rw [hlca_def] at hEq; rw [hEq] at hlt; exact Nat.lt_irrefl _ hlt
    · obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hxv
      simp only [htv_def, List.length_drop, List.getElem_drop] at hi hEq
      have hlt := hcv.depth_lt_of_lt (i := L) (j := k + i) (by omega) (by omega)
      rw [← hlca_eq2] at hEq; rw [hEq] at hlt; exact Nat.lt_irrefl _ hlt
  have hcycBases_nodup : cycBases.Nodup := List.nodup_cons.mpr ⟨hlca_not_tail, hcycTail_nodup⟩
  -- Unpack lookupBlossoms, links, Bnew, restTops, topMatches', lbl'
  set subs := (lookupBlossoms cycBases st.tops).ret with hsubs_def
  obtain ⟨hsubs_len0, hsubs_elem⟩ := lookupBlossoms_spec h.nodup_bases hcyc_mem_tops
  have hsubs_len : subs.length = cycBases.length := hsubs_len0
  set links := (buildShrinkLinks st.parent u v tu tv).ret with hlinks_def
  set Bnew := Blossom.node 0 subs links with hBnew_def
  set restTops := st.tops.filter fun B => !decide (B.base ∈ cycBases) with hrestTops_def
  set topMatches' := st.topMatches.filter fun e =>
    !(decide (e.1 ∈ cycTail) || decide (e.2 ∈ cycTail)) with htm'_def
  set lbl' := (fillVerts Bnew.verts .outer st.label).ret with hlbl'_def
  set st' := (shrinkOp st u v).ret with hst'_def
  have hst'_eq : st'.y = st.y ∧ st'.tops = Bnew :: restTops ∧ st'.topMatches = topMatches' ∧
      st'.label = lbl' ∧ st'.parent = st.parent ∧ st'.depth = st.depth := by
    simp only [hst'_def, shrinkOp, TimeM.ret_bind, ← hown_def, hown_u, hown_v, ← hchu_def,
      ← hchv_def, ← hk_def, ← hL_def, hlca_getD, ← htu_def, ← htv_def, ← hcycTail_def,
      ← hcycBases_def, ← hsubs_def, ← hlinks_def, ← hBnew_def, filterOutBases_eq_filter,
      ← hrestTops_def, filterOutMatches_eq_filter, ← htm'_def, ← hlbl'_def, TimeM.ret_pure]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hy', htops', htm', hlbl', hpar', hdep'⟩ := hst'_eq
  -- Permutation split: st.tops.Perm (subs ++ restTops)
  have hsubs_map_base : subs.map Blossom.base = cycBases := by
    apply List.ext_getElem (by rw [List.length_map, hsubs_len])
    intro i hi1 hi2
    rw [List.getElem_map]
    exact (hsubs_elem i hi2 (by rw [hsubs_len]; exact hi2)).2
  have hsubs_sub : ∀ s ∈ subs, s ∈ st.tops := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    exact (hsubs_elem i (hsubs_len ▸ hi) hi).1
  have htops_perm : st.tops.Perm (subs ++ restTops) := by
    refine perm_split_by_bases h.nodup_bases (hsubs_map_base ▸ hcycBases_nodup) hsubs_sub ?_ ?_
    · intro s hs
      rw [← hsubs_map_base]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    · intro B hB hBb
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hBb
      have hs := hsubs_elem i hi (by omega)
      have hBEq : B = subs[i]'(by omega) := h.eq_of_base_eq hB hs.1 (hEq.symm.trans hs.2.symm)
      rw [hBEq]; exact List.getElem_mem (by omega)
  have hrest_mem : ∀ C ∈ restTops, C ∈ st.tops ∧ C.base ∉ cycBases := by
    intro C hC
    simp only [hrestTops_def, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hC
    exact hC
  have hrest_of_not_cyc : ∀ C ∈ st.tops, C.base ∉ cycBases → C ∈ restTops := by
    intro C hC hnot
    simp only [hrestTops_def, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not]
    exact ⟨hC, hnot⟩
  -- Key properties of cycBases indexing
  have hcyc_get : ∀ i (hi : i < cycBases.length),
      (i = 0 → cycBases[i]'hi = lca) ∧
      (∀ (_ : 0 < i) (_ : i ≤ 2 * a), cycBases[i]'hi = chu[L + i]'(by omega)) ∧
      (∀ (_ : 2 * a < i), cycBases[i]'hi = chv[L + cycBases.length - i]'(by omega)) := by
    intro i hi
    refine ⟨fun h0 => by subst h0; rfl, fun hpos hle => ?_, fun hgt => ?_⟩
    · have hi1 : i - 1 < tu.length := by omega
      have h1 : cycBases[i]'hi = cycTail[i - 1]'(by omega) := by
        cases i with
        | zero => omega
        | succ j => rfl
      have h2 : cycTail[i - 1]'(by omega) = tu[i - 1]'hi1 := by
        simp only [hcycTail_def]; exact List.getElem_append_left hi1
      have h3 : tu[i - 1]'hi1 = chu[k + (i - 1)]'(by omega) := by
        simp only [htu_def, List.getElem_drop]
      rw [h1, h2, h3]; congr 1; omega
    · have h1 : cycBases[i]'hi = cycTail[i - 1]'(by omega) := by
        cases i with
        | zero => omega
        | succ j => rfl
      have h2 : cycTail[i - 1]'(by omega) = tv.reverse[i - 1 - tu.length]'(by
          rw [List.length_reverse]; omega) := by
        simp only [hcycTail_def]; exact List.getElem_append_right (by omega)
      have h3 : tv.reverse[i - 1 - tu.length]'(by rw [List.length_reverse]; omega) =
          tv[tv.length - 1 - (i - 1 - tu.length)]'(by omega) := List.getElem_reverse _
      have h4 : tv[tv.length - 1 - (i - 1 - tu.length)]'(by omega) =
          chv[k + (tv.length - 1 - (i - 1 - tu.length))]'(by omega) := by
        simp only [htv_def, List.getElem_drop]
      rw [h1, h2, h3, h4]; congr 1; omega
  have hcyc_2a : cycBases[2 * a]'(by omega) = Bu.base := by
    by_cases ha0 : a = 0
    · have hlenu : chu.length = L + 1 := by
        have : tu.length = 0 := by omega
        rw [htu_def, List.length_drop] at this; omega
      have := hcu.last_eq
      have hidx : chu.length - 1 = L := by omega
      simpa only [ha0, Nat.mul_zero, hcycBases_def, List.getElem_cons_zero, hidx] using this
    · have h1 := (hcyc_get (2 * a) (by omega)).2.1 (by omega) (le_refl _)
      have hidx : L + 2 * a = chu.length - 1 := by
        have := htu_len; rw [htu_def, List.length_drop] at this; omega
      rw [h1]; simpa only [hidx] using hcu.last_eq
  have hcyc_2a1 : cycBases[(2 * a + 1) % cycBases.length]'(Nat.mod_lt _ (by omega)) = Bv.base := by
    by_cases hb0 : b = 0
    · have hmod : (2 * a + 1) % cycBases.length = 0 := by
        rw [show 2 * a + 1 = cycBases.length by omega, Nat.mod_self]
      have hlenv : chv.length = L + 1 := by
        have : tv.length = 0 := by omega
        rw [htv_def, List.length_drop] at this; omega
      have := hcv.last_eq
      have hidx : chv.length - 1 = L := by omega
      have h0 : cycBases[(2 * a + 1) % cycBases.length]'(Nat.mod_lt _ (by omega)) = lca := by
        simp only [hmod]; rfl
      rw [h0, ← hlca_eq2]
      simpa only [hidx] using this
    · have hlt : 2 * a + 1 < cycBases.length := by omega
      have hmod : (2 * a + 1) % cycBases.length = 2 * a + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      have h1 := (hcyc_get (2 * a + 1) hlt).2.2 (by omega)
      have hidx : L + cycBases.length - (2 * a + 1) = chv.length - 1 := by
        have := htv_len; rw [htv_def, List.length_drop] at this; omega
      rw [h1]; simpa only [hidx] using hcv.last_eq
  -- Length and elements of links
  have hlinks_eq : links =
      tu.map (fun x => (st.parent x).getD (0, 0)) ++
        (u, v) :: tv.reverse.map (fun x =>
          let e := (st.parent x).getD (0, 0)
          (e.2, e.1)) := by
    simp [hlinks_def, buildShrinkLinks]
  have hlinks_len : links.length = subs.length := by
    rw [hlinks_eq, List.length_append, List.length_cons, List.length_map, List.length_map,
      List.length_reverse, htu_len, htv_len, hsubs_len, hK_len]
    omega
  -- Link specification at every index i < cycBases.length
  have hlink_all : ∀ i (hi : i < cycBases.length) (hli : i < links.length),
      (links[i]'hli).1 ∈ (subs[i]'(by omega)).verts ∧
      (links[i]'hli).2 ∈ (subs[(i + 1) % subs.length]'(Nat.mod_lt _ (by omega))).verts ∧
      dualLHS st.y st.allOddSets (links[i]'hli).1 (links[i]'hli).2 =
        w (links[i]'hli).1 (links[i]'hli).2 ∧
      (i % 2 = 1 →
        (links[i]'hli).1 = (subs[i]'(by omega)).base ∧
        (links[i]'hli).2 = (subs[(i + 1) % subs.length]'(Nat.mod_lt _ (by omega))).base) := by
    intro i hi hli
    have hsi := hsubs_elem i hi (by omega)
    have hnext_lt : (i + 1) % cycBases.length < cycBases.length := Nat.mod_lt _ (by omega)
    have hsnext := hsubs_elem ((i + 1) % cycBases.length) hnext_lt (by omega)
    have hsub_next_eq : subs[(i + 1) % subs.length]'(Nat.mod_lt _ (by omega)) =
        subs[(i + 1) % cycBases.length]'(by omega) := by congr 1; rw [hsubs_len]
    rw [hsub_next_eq]
    by_cases h1 : i < 2 * a
    · have hli_u : i < (tu.map fun x => (st.parent x).getD (0, 0)).length := by
        rw [List.length_map, htu_len]; exact h1
      have hlink_i : links[i]'hli = (st.parent (chu[L + i + 1]'(by omega))).getD (0, 0) := by
        have h1' : links[i]'hli =
            (tu.map (fun x => (st.parent x).getD (0, 0)) ++
              (u, v) :: tv.reverse.map (fun x =>
                let e := (st.parent x).getD (0, 0); (e.2, e.1)))[i]'(by
              simpa only [← hlinks_eq] using hli) := by simp only [hlinks_eq]
        rw [h1', List.getElem_append_left hli_u, List.getElem_map]
        simp only [htu_def, List.getElem_drop]
        congr 3; omega
      have hmod : (i + 1) % cycBases.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hbase_i : (subs[i]'(by omega)).base = chu[L + i]'(by omega) := by
        rw [hsi.2]
        by_cases hi0 : i = 0
        · subst hi0; simp [hcycBases_def, hlca_def]
        · exact (hcyc_get i hi).2.1 (by omega) (by omega)
      have hbase_next : (subs[(i + 1) % cycBases.length]'(by omega)).base =
          chu[L + i + 1]'(by omega) := by
        simp only [hmod]
        rw [(hsubs_elem (i + 1) (by omega) (by omega)).2]
        exact (hcyc_get (i + 1) (by omega)).2.1 (by omega) (by omega)
      by_cases hpar : i % 2 = 0
      · obtain ⟨p, c, hpar_eq, hpB, hcB, htight_pc⟩ := hcu.step_odd (L + i) (by omega) (by omega)
        rw [hlink_i, hpar_eq, Option.getD_some]
        exact ⟨hpB _ hsi.1 hbase_i, hcB _ hsnext.1 hbase_next, htight_pc, fun ho => by omega⟩
      · have hodd_i : (L + i) % 2 = 1 := by omega
        obtain ⟨hpar_eq, hmem_m⟩ := hcu.step_even (L + i) (by omega) hodd_i
        rw [hlink_i, hpar_eq, Option.getD_some]
        have htight_m : dualLHS st.y st.allOddSets (chu[L + i]'(by omega))
            (chu[L + i + 1]'(by omega)) = w (chu[L + i]'(by omega))
            (chu[L + i + 1]'(by omega)) := by
          rcases hmem_m with hm | hm
          · exact h.topMatches_tight _ hm
          · rw [dualLHS_comm, hsymm]; exact h.topMatches_tight _ hm
        refine ⟨hbase_i ▸ (h.tops_valid _ hsi.1).base_mem_verts,
          hbase_next ▸ (h.tops_valid _ hsnext.1).base_mem_verts,
          htight_m, fun _ => ⟨hbase_i.symm, hbase_next.symm⟩⟩
    · by_cases h2 : i = 2 * a
      · subst h2
        have hlink_i : links[2 * a]'hli = (u, v) := by
          have h1' : links[2 * a]'hli =
              (tu.map (fun x => (st.parent x).getD (0, 0)) ++
                (u, v) :: tv.reverse.map (fun x =>
                  let e := (st.parent x).getD (0, 0); (e.2, e.1)))[2 * a]'(by
                simpa only [← hlinks_eq] using hli) := by simp only [hlinks_eq]
          rw [h1', List.getElem_append_right (by rw [List.length_map, htu_len])]
          simp [htu_len]
        rw [hlink_i]
        have hBu_eq : subs[2 * a]'(by omega) = Bu :=
          h.eq_of_base_eq hsi.1 hBu (hsi.2.trans hcyc_2a)
        have hBv_eq : subs[(2 * a + 1) % cycBases.length]'(by omega) = Bv :=
          h.eq_of_base_eq hsnext.1 hBv (hsnext.2.trans hcyc_2a1)
        rw [hBu_eq, hBv_eq]
        exact ⟨hu, hv, htight, fun ho => by omega⟩
      · have hgt : 2 * a < i := by omega
        have hbase_i : (subs[i]'(by omega)).base = chv[L + cycBases.length - i]'(by omega) :=
          hsi.2.trans ((hcyc_get i hi).2.2 hgt)
        have hbase_next : (subs[(i + 1) % cycBases.length]'(by omega)).base =
            chv[L + cycBases.length - i - 1]'(by omega) := by
          by_cases hlast : i + 1 = cycBases.length
          · have hmod : (i + 1) % cycBases.length = 0 := by rw [hlast, Nat.mod_self]
            have hidx : L + cycBases.length - i - 1 = L := by omega
            simp only [hmod, hidx, hlca_eq2]
            rw [(hsubs_elem 0 (by omega) (by omega)).2]
            rfl
          · have hmod : (i + 1) % cycBases.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            rw [(hsubs_elem (i + 1) (by omega) (by omega)).2,
              (hcyc_get (i + 1) (by omega)).2.2 (by omega)]
            rfl
        have hlink_i : links[i]'hli =
            let e := (st.parent (chv[L + cycBases.length - i]'(by omega))).getD (0, 0)
            (e.2, e.1) := by
          have h1' : links[i]'hli =
              (tu.map (fun x => (st.parent x).getD (0, 0)) ++
                (u, v) :: tv.reverse.map (fun x =>
                  let e := (st.parent x).getD (0, 0); (e.2, e.1)))[i]'(by
                simpa only [← hlinks_eq] using hli) := by simp only [hlinks_eq]
          rw [h1', List.getElem_append_right (by rw [List.length_map, htu_len]; omega)]
          have hsub : i - (tu.map fun x => (st.parent x).getD (0, 0)).length =
              (i - (2 * a + 1)) + 1 := by rw [List.length_map, htu_len]; omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_reverse]
          simp only [htv_def, List.getElem_drop]
          have htv_idx : k + ((chv.drop k).length - 1 - (i - (2 * a + 1))) =
              L + cycBases.length - i := by rw [List.length_drop]; omega
          simp only [htv_idx]
        set idx := L + cycBases.length - i - 1 with hidx_def
        have hidx_succ : idx + 1 = L + cycBases.length - i := by omega
        by_cases hpar : i % 2 = 0
        · have hev_idx : idx % 2 = 0 := by omega
          obtain ⟨p, c, hpar_eq, hpB, hcB, htight_pc⟩ := hcv.step_odd idx (by omega) hev_idx
          simp only [hidx_succ] at hpar_eq hcB
          rw [hlink_i, hpar_eq, Option.getD_some]
          exact ⟨hcB _ hsi.1 hbase_i, hpB _ hsnext.1 hbase_next,
            by rw [dualLHS_comm, hsymm]; exact htight_pc, fun ho => by omega⟩
        · have hodd_idx : idx % 2 = 1 := by omega
          obtain ⟨hpar_eq, hmem_m⟩ := hcv.step_even idx (by omega) hodd_idx
          simp only [hidx_succ] at hpar_eq hmem_m
          rw [hlink_i, hpar_eq, Option.getD_some]
          have htight_m : dualLHS st.y st.allOddSets (chv[L + cycBases.length - i]'(by omega))
              (chv[idx]'(by omega)) = w (chv[L + cycBases.length - i]'(by omega))
              (chv[idx]'(by omega)) := by
            rcases hmem_m with hm | hm
            · rw [dualLHS_comm, hsymm]; exact h.topMatches_tight _ hm
            · exact h.topMatches_tight _ hm
          refine ⟨hbase_i ▸ (h.tops_valid _ hsi.1).base_mem_verts,
            hbase_next ▸ (h.tops_valid _ hsnext.1).base_mem_verts,
            htight_m, fun _ => ⟨hbase_i.symm, hbase_next.symm⟩⟩
  -- Bnew is valid and its base is lca
  have hsubs_verts_nodup : (subs.flatMap Blossom.verts).Nodup := by
    have hnd := (htops_perm.flatMap (fun _ _ => List.Perm.refl _)).nodup_iff.mp h.nodup_verts
    rw [List.flatMap_append] at hnd
    exact hnd.of_append_left
  have hBnew_valid : Bnew.IsValid := by
    refine Blossom.IsValid.node (le_refl 0) (by omega)
      ⟨a + b, by rw [hsubs_len, hK_len]; omega⟩ hlinks_len
      (fun s hs => h.tops_valid s (hsubs_sub s hs)) hsubs_verts_nodup ?_ ?_
    · intro i hi hli
      have h' := hlink_all i (hsubs_len ▸ hi) hli
      exact ⟨h'.1, h'.2.1⟩
    · intro i hi1 hi2 hli
      have h' := hlink_all (2 * i + 1) (by omega) hli
      have hmod : (2 * i + 1 + 1) % subs.length = 2 * i + 2 := Nat.mod_eq_of_lt hi2
      simpa only [hmod] using h'.2.2.2 (by omega)
  have hBnew_base : Bnew.base = lca := by
    have h0 : (subs[0]'(by omega)).base = cycBases[0]'(by omega) :=
      (hsubs_elem 0 (by omega) (by omega)).2
    cases hs : subs with
    | nil => simp [hs] at hsubs_len
    | cons s0 rest =>
      rw [hBnew_def, hs]
      change s0.base = lca
      simpa only [hs, List.getElem_cons_zero, hcycBases_def] using h0
  -- dualLHS is completely unchanged
  have hallOddSets_perm : st'.allOddSets.Perm ((Bnew.vertSet, (0 : ℝ)) :: st.allOddSets) := by
    rw [BlossomState.allOddSets_eq_flatMap_of_tops_eq htops', List.flatMap_cons, hBnew_def,
      Blossom.oddSets_node, List.cons_append]
    apply List.Perm.cons
    rw [← List.flatMap_append]
    exact (BlossomState.allOddSets_perm_flatMap_of_tops_perm htops_perm).symm
  have hdual_eq : ∀ x y : Fin N,
      dualLHS st'.y st'.allOddSets x y = dualLHS st.y st.allOddSets x y := by
    intro x y
    rw [hy', dualLHS_perm st.y hallOddSets_perm, dualLHS_cons_zero]
  -- Every base in cycTail has its matched partner ALSO in cycTail
  have htail_partner : ∀ x ∈ cycTail, ∃ y ∈ cycTail, memUndir (x, y) st.topMatches := by
    intro x hx
    simp only [hcycTail_def, List.mem_append, List.mem_reverse] at hx
    rcases hx with hxu | hxv
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxu
      simp only [htu_def, List.length_drop, List.getElem_drop] at hi ⊢
      by_cases hpar : i % 2 = 0
      · have hi1 : k + i + 1 < chu.length := by omega
        obtain ⟨_, hm⟩ := hcu.step_even (k + i) hi1 (by omega)
        refine ⟨chu[k + i + 1]'hi1, ?_, hm⟩
        rw [hcycTail_def, List.mem_append]
        exact Or.inl (List.mem_iff_getElem.mpr
          ⟨i + 1, by rw [htu_def, List.length_drop]; omega, by simp [htu_def, Nat.add_assoc]⟩)
      · obtain ⟨_, hm⟩ := hcu.step_even (k + i - 1) (by omega) (by omega)
        have hidx : k + i - 1 + 1 = k + i := by omega
        simp only [hidx] at hm
        refine ⟨chu[k + i - 1]'(by omega), ?_, memUndir_comm.mpr hm⟩
        rw [hcycTail_def, List.mem_append]
        exact Or.inl (List.mem_iff_getElem.mpr
          ⟨i - 1, by rw [htu_def, List.length_drop]; omega, by simp [htu_def]; congr 1; omega⟩)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxv
      simp only [htv_def, List.length_drop, List.getElem_drop] at hi ⊢
      by_cases hpar : i % 2 = 0
      · have hi1 : k + i + 1 < chv.length := by omega
        obtain ⟨_, hm⟩ := hcv.step_even (k + i) hi1 (by omega)
        refine ⟨chv[k + i + 1]'hi1, ?_, hm⟩
        rw [hcycTail_def, List.mem_append, List.mem_reverse]
        exact Or.inr (List.mem_iff_getElem.mpr
          ⟨i + 1, by rw [htv_def, List.length_drop]; omega, by simp [htv_def, Nat.add_assoc]⟩)
      · obtain ⟨_, hm⟩ := hcv.step_even (k + i - 1) (by omega) (by omega)
        have hidx : k + i - 1 + 1 = k + i := by omega
        simp only [hidx] at hm
        refine ⟨chv[k + i - 1]'(by omega), ?_, memUndir_comm.mpr hm⟩
        rw [hcycTail_def, List.mem_append, List.mem_reverse]
        exact Or.inr (List.mem_iff_getElem.mpr
          ⟨i - 1, by rw [htv_def, List.length_drop]; omega, by simp [htv_def]; congr 1; omega⟩)
  have hmatch_closed : ∀ e ∈ st.topMatches, (e.1 ∈ cycTail ↔ e.2 ∈ cycTail) := by
    intro e he
    constructor
    · intro h1
      obtain ⟨y, hy, hmy⟩ := htail_partner e.1 h1
      have hme : memUndir (e.1, e.2) st.topMatches := Or.inl he
      rw [h.unique_partner hme hmy]; exact hy
    · intro h2
      obtain ⟨y, hy, hmy⟩ := htail_partner e.2 h2
      have hme : memUndir (e.2, e.1) st.topMatches := Or.inr he
      rw [h.unique_partner hme hmy]; exact hy
  have hmem_tm'_iff : ∀ e, e ∈ topMatches' ↔
      e ∈ st.topMatches ∧ e.1 ∉ cycTail ∧ e.2 ∉ cycTail := by
    intro e
    simp only [htm'_def, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
  have hend_tm'_iff : ∀ x, x ∈ endpoints topMatches' ↔
      x ∈ endpoints st.topMatches ∧ x ∉ cycTail := by
    intro x
    constructor
    · intro hx
      obtain ⟨e, he, rfl | rfl⟩ := mem_endpoints.mp hx
      · obtain ⟨he0, h1, _⟩ := (hmem_tm'_iff e).mp he
        exact ⟨mem_endpoints.mpr ⟨e, he0, Or.inl rfl⟩, h1⟩
      · obtain ⟨he0, _, h2⟩ := (hmem_tm'_iff e).mp he
        exact ⟨mem_endpoints.mpr ⟨e, he0, Or.inr rfl⟩, h2⟩
    · rintro ⟨hx, hnot⟩
      obtain ⟨e, he, rfl | rfl⟩ := mem_endpoints.mp hx
      · have h2 : e.2 ∉ cycTail := fun hm => hnot ((hmatch_closed e he).mpr hm)
        exact mem_endpoints.mpr ⟨e, (hmem_tm'_iff e).mpr ⟨he, hnot, h2⟩, Or.inl rfl⟩
      · have h1 : e.1 ∉ cycTail := fun hm => hnot ((hmatch_closed e he).mp hm)
        exact mem_endpoints.mpr ⟨e, (hmem_tm'_iff e).mpr ⟨he, h1, hnot⟩, Or.inr rfl⟩
  have hlbl'_in : ∀ x ∈ Bnew.verts, lbl' x = .outer :=
    fun x hx => by simp [hlbl'_def, fillVerts_apply, hx]
  have hlbl'_out : ∀ x ∉ Bnew.verts, lbl' x = st.label x :=
    fun x hx => by simp [hlbl'_def, fillVerts_apply, hx]
  have hdisj_rest_Bnew : ∀ C ∈ restTops, ∀ x ∈ C.verts, x ∉ Bnew.verts := by
    intro C hC x hxC hxB
    rw [hBnew_def, Blossom.verts_node, List.mem_flatMap] at hxB
    obtain ⟨s, hs, hxs⟩ := hxB
    have hEq := h.eq_of_mem_verts (hrest_mem C hC).1 (hsubs_sub s hs) hxC hxs
    have hsb : s.base ∈ cycBases := by
      rw [← hsubs_map_base]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    exact (hrest_mem C hC).2 (hEq ▸ hsb)
  have hsubs_depth_ge : ∀ s ∈ subs, st.depth lca ≤ st.depth s.base := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    rw [(hsubs_elem i (hsubs_len ▸ hi) hi).2]
    by_cases hi0 : i = 0
    · subst hi0; simp [hcycBases_def]
    · by_cases hle : i ≤ 2 * a
      · rw [(hcyc_get i (hsubs_len ▸ hi)).2.1 (by omega) hle]
        exact Nat.le_of_lt (hcu.depth_lt_of_lt (i := L) (j := L + i) (by omega) (by omega))
      · rw [(hcyc_get i (hsubs_len ▸ hi)).2.2 (by omega), ← hlca_eq2]
        exact Nat.le_of_lt (hcv.depth_lt_of_lt (i := L)
          (j := L + cycBases.length - i) (by omega) (by omega))
  -- Prove BlossomInv w st'
  have hinv' : BlossomInv w st' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro C hC
      rw [htops', List.mem_cons] at hC
      rcases hC with rfl | hr
      · exact hBnew_valid
      · exact h.tops_valid C (hrest_mem C hr).1
    · rw [htops', List.flatMap_cons, hBnew_def, Blossom.verts_node, ← List.flatMap_append]
      exact (htops_perm.symm.flatMap (fun _ _ => List.Perm.refl _)).trans h.tops_partition
    · intro x y hne'; rw [hdual_eq]; exact h.dual_feas x y hne'
    · intro C hC e he
      rw [hdual_eq]
      rw [htops', List.mem_cons] at hC
      rcases hC with rfl | hr
      · rw [hBnew_def, Blossom.cycleEdgesAll_node, List.mem_append] at he
        rcases he with hel | hes
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hel
          exact (hlink_all i (by omega) hi).2.2.1
        · obtain ⟨s, hs, hes'⟩ := List.mem_flatMap.mp hes
          exact h.cycle_tight s (hsubs_sub s hs) e hes'
      · exact h.cycle_tight C (hrest_mem C hr).1 e he
    · rw [htm']
      exact (sublist_endpoints_of_sublist List.filter_sublist).nodup h.topMatches_nodup
    · intro e he
      rw [htm'] at he
      obtain ⟨he0, h1not, h2not⟩ := (hmem_tm'_iff e).mp he
      obtain ⟨⟨B1, hB1, he1⟩, ⟨B2, hB2, he2⟩⟩ := h.topMatches_bases e he0
      constructor
      · by_cases h1 : B1.base ∈ cycBases
        · have hEq : B1.base = lca := by
            rw [hcycBases_def, List.mem_cons] at h1
            exact h1.resolve_right (he1 ▸ h1not)
          exact ⟨Bnew, by rw [htops']; exact List.mem_cons_self,
            he1.trans (hEq.trans hBnew_base.symm)⟩
        · exact ⟨B1, by rw [htops']; exact List.mem_cons_of_mem _ (hrest_of_not_cyc B1 hB1 h1), he1⟩
      · by_cases h2 : B2.base ∈ cycBases
        · have hEq : B2.base = lca := by
            rw [hcycBases_def, List.mem_cons] at h2
            exact h2.resolve_right (he2 ▸ h2not)
          exact ⟨Bnew, by rw [htops']; exact List.mem_cons_self,
            he2.trans (hEq.trans hBnew_base.symm)⟩
        · exact ⟨B2, by rw [htops']; exact List.mem_cons_of_mem _ (hrest_of_not_cyc B2 hB2 h2), he2⟩
    · intro e he
      rw [htm'] at he
      rw [hdual_eq]
      exact h.topMatches_tight e ((hmem_tm'_iff e).mp he).1
    · intro C hC x hx
      rw [hlbl']
      rw [htops', List.mem_cons] at hC
      rcases hC with rfl | hr
      · rw [hlbl'_in x hx, hlbl'_in Bnew.base hBnew_valid.base_mem_verts]
      · rw [hlbl'_out x (hdisj_rest_Bnew C hr x hx), hlbl'_out C.base
          (hdisj_rest_Bnew C hr C.base (h.tops_valid C (hrest_mem C hr).1).base_mem_verts)]
        exact h.label_uniform C (hrest_mem C hr).1 x hx
    · intro C hC hfr
      rw [htops', List.mem_cons] at hC
      rcases hC with rfl | hr
      · rw [hlbl', hlbl'_in Bnew.base hBnew_valid.base_mem_verts] at hfr; cases hfr
      · have hfr0 : st.label C.base = .free := by
          rw [hlbl', hlbl'_out C.base
            (hdisj_rest_Bnew C hr C.base (h.tops_valid C (hrest_mem C hr).1).base_mem_verts)] at hfr
          exact hfr
        obtain ⟨hp0, hm0⟩ := h.free_spec C (hrest_mem C hr).1 hfr0
        have hnot_tail : C.base ∉ cycTail := fun hm =>
          (hrest_mem C hr).2 (by rw [hcycBases_def]; exact List.mem_cons_of_mem _ hm)
        exact ⟨by rw [hpar']; exact hp0,
          by rw [htm']; exact (hend_tm'_iff C.base).mpr ⟨hm0, hnot_tail⟩⟩
    · intro C hC hout
      rw [htops', List.mem_cons] at hC
      rcases hC with rfl | hr
      · obtain ⟨Blca, hBlca, hBlca_b⟩ := hcu.mem_tops L hL_lt1
        have hBlca_out : st.label Blca.base = .outer := by
          rw [hBlca_b]; have := hcu.label_parity L hL_lt1; simpa [hL_ev] using this
        rw [hBnew_base, hpar', htm', hdep', hlca_def, ← hBlca_b]
        rcases h.outer_spec Blca hBlca hBlca_out with ⟨hp0, hnotm, hd0⟩ |
          ⟨p, Bp, hp0, hBp, hpEq, hBp_in, hBp_lt, hmem⟩
        · left
          refine ⟨hp0, ?_, hd0⟩
          intro hm; exact hnotm ((hend_tm'_iff Blca.base).mp hm).1
        · right
          have hBp_not_cyc : Bp.base ∉ cycBases := by
            intro hmem_c
            obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hmem_c
            have hs := hsubs_elem i hi (by omega)
            have hBEq : Bp = subs[i]'(by omega) :=
              h.eq_of_base_eq hBp hs.1 (hEq.symm.trans hs.2.symm)
            have hge := hsubs_depth_ge _ (hBEq ▸ List.getElem_mem (by omega))
            rw [hlca_def, ← hBlca_b] at hge; omega
          have hBp_rest := hrest_of_not_cyc Bp hBp hBp_not_cyc
          have hp_not_tail : p ∉ cycTail := fun hm =>
            hBp_not_cyc (by rw [← hpEq, hcycBases_def]; exact List.mem_cons_of_mem _ hm)
          have hBlca_not_tail : Blca.base ∉ cycTail := by
            rw [hBlca_b, ← hlca_def]; exact hlca_not_tail
          refine ⟨p, Bp, hp0, by rw [htops']; exact List.mem_cons_of_mem _ hBp_rest,
            hpEq, ?_, hBp_lt, ?_⟩
          · rw [hlbl', hlbl'_out Bp.base (hdisj_rest_Bnew Bp hBp_rest Bp.base
              (h.tops_valid Bp hBp).base_mem_verts)]
            exact hBp_in
          · rcases hmem with hm | hm
            · exact Or.inl ((hmem_tm'_iff _).mpr ⟨hm, hp_not_tail, hBlca_not_tail⟩)
            · exact Or.inr ((hmem_tm'_iff _).mpr ⟨hm, hBlca_not_tail, hp_not_tail⟩)
      · have hout0 : st.label C.base = .outer := by
          rw [hlbl', hlbl'_out C.base (hdisj_rest_Bnew C hr C.base
            (h.tops_valid C (hrest_mem C hr).1).base_mem_verts)] at hout
          exact hout
        have hC_not_tail : C.base ∉ cycTail := fun hm =>
          (hrest_mem C hr).2 (by rw [hcycBases_def]; exact List.mem_cons_of_mem _ hm)
        rw [hpar', htm', hdep']
        rcases h.outer_spec C (hrest_mem C hr).1 hout0 with ⟨hp0, hnotm, hd0⟩ |
          ⟨p, Bp, hp0, hBp, hpEq, hBp_in, hBp_lt, hmem⟩
        · left
          exact ⟨hp0, fun hm => hnotm ((hend_tm'_iff C.base).mp hm).1, hd0⟩
        · right
          have hp_not_tail : p ∉ cycTail := by
            intro hm
            rcases hmem with h1 | h2
            · exact hC_not_tail ((hmatch_closed _ h1).mp hm)
            · exact hC_not_tail ((hmatch_closed _ h2).mpr hm)
          have hBp_not_cyc : Bp.base ∉ cycBases := by
            rw [hcycBases_def, List.mem_cons]
            rintro (hEq | htail)
            · have := hcu.label_parity L hL_lt1
              simp only [hL_ev, ↓reduceIte] at this
              rw [hEq, hlca_def, this] at hBp_in; cases hBp_in
            · exact hp_not_tail (hpEq ▸ htail)
          have hBp_rest := hrest_of_not_cyc Bp hBp hBp_not_cyc
          refine ⟨p, Bp, hp0, by rw [htops']; exact List.mem_cons_of_mem _ hBp_rest,
            hpEq, ?_, hBp_lt, ?_⟩
          · rw [hlbl', hlbl'_out Bp.base (hdisj_rest_Bnew Bp hBp_rest Bp.base
              (h.tops_valid Bp hBp).base_mem_verts)]
            exact hBp_in
          · rcases hmem with hm | hm
            · exact Or.inl ((hmem_tm'_iff _).mpr ⟨hm, hp_not_tail, hC_not_tail⟩)
            · exact Or.inr ((hmem_tm'_iff _).mpr ⟨hm, hC_not_tail, hp_not_tail⟩)
    · intro C hC hin
      rw [htops', List.mem_cons] at hC
      rcases hC with rfl | hr
      · rw [hlbl', hlbl'_in Bnew.base hBnew_valid.base_mem_verts] at hin; cases hin
      · have hin0 : st.label C.base = .inner := by
          rw [hlbl', hlbl'_out C.base (hdisj_rest_Bnew C hr C.base
            (h.tops_valid C (hrest_mem C hr).1).base_mem_verts)] at hin
          exact hin
        obtain ⟨hm0, p, c, Bp, hpar0, hc0, hBp, hp0, hBp_out, hBp_lt, ht0⟩ :=
          h.inner_spec C (hrest_mem C hr).1 hin0
        have hC_not_tail : C.base ∉ cycTail := fun hm =>
          (hrest_mem C hr).2 (by rw [hcycBases_def]; exact List.mem_cons_of_mem _ hm)
        refine ⟨by rw [htm']; exact (hend_tm'_iff C.base).mpr ⟨hm0, hC_not_tail⟩, ?_⟩
        by_cases hBp_cyc : Bp.base ∈ cycBases
        · obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hBp_cyc
          have hs := hsubs_elem i hi (by omega)
          have hBEq : Bp = subs[i]'(by omega) :=
            h.eq_of_base_eq hBp hs.1 (hEq.symm.trans hs.2.symm)
          have hBp_sub : Bp ∈ subs := hBEq ▸ List.getElem_mem (by omega)
          refine ⟨p, c, Bnew, by rw [hpar']; exact hpar0, hc0,
            by rw [htops']; exact List.mem_cons_self,
            by rw [hBnew_def, Blossom.verts_node]; exact List.mem_flatMap.mpr ⟨Bp, hBp_sub, hp0⟩,
            by rw [hlbl']; exact hlbl'_in Bnew.base hBnew_valid.base_mem_verts,
            by rw [hdep', hBnew_base]; exact Nat.lt_of_le_of_lt (hsubs_depth_ge Bp hBp_sub) hBp_lt,
            by rw [hdual_eq]; exact ht0⟩
        · have hBp_rest := hrest_of_not_cyc Bp hBp hBp_cyc
          refine ⟨p, c, Bp, by rw [hpar']; exact hpar0, hc0,
            by rw [htops']; exact List.mem_cons_of_mem _ hBp_rest, hp0,
            by
              rw [hlbl', hlbl'_out Bp.base (hdisj_rest_Bnew Bp hBp_rest Bp.base
                (h.tops_valid Bp hBp).base_mem_verts)]
              exact hBp_out,
            by rw [hdep']; exact hBp_lt,
            by rw [hdual_eq]; exact ht0⟩
    · intro e he
      rw [htm'] at he
      obtain ⟨he0, h1not, h2not⟩ := (hmem_tm'_iff e).mp he
      have hlbl_eq_end : ∀ x, x ∈ endpoints st.topMatches → x ∉ cycTail →
          lbl' x = st.label x := by
        intro x hx hxnot
        by_cases hxB : x ∈ Bnew.verts
        · rw [hBnew_def, Blossom.verts_node, List.mem_flatMap] at hxB
          obtain ⟨s, hs, hxs⟩ := hxB
          obtain ⟨Bx, hBx, hBxb⟩ := List.mem_map.mp (h.endpoints_topMatches_subset_bases hx)
          have hEq := h.eq_of_mem_verts hBx (hsubs_sub s hs)
            (hBxb ▸ (h.tops_valid Bx hBx).base_mem_verts) hxs
          have hsb : s.base ∈ cycBases := by
            rw [← hsubs_map_base]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
          have hxlca : x = lca := by
            rw [← hEq, hBxb, hcycBases_def, List.mem_cons] at hsb
            exact hsb.resolve_right hxnot
          rw [hlbl'_in x (by
            rw [hBnew_def, Blossom.verts_node]; exact List.mem_flatMap.mpr ⟨s, hs, hxs⟩)]
          have := hcu.label_parity L hL_lt1
          simp only [hL_ev, ↓reduceIte] at this
          rw [hxlca, hlca_def, this]
        · exact hlbl'_out x hxB
      have hl1 := hlbl_eq_end e.1 (mem_endpoints.mpr ⟨e, he0, Or.inl rfl⟩) h1not
      have hl2 := hlbl_eq_end e.2 (mem_endpoints.mpr ⟨e, he0, Or.inr rfl⟩) h2not
      rw [hlbl', hpar', hl1, hl2]
      exact h.match_label_compat e he0
  -- Potential strictly decreases
  have hpot : st'.potential < st.potential := by
    have houter_lt : st.outerVertCount < st'.outerVertCount := by
      have hmono : ∀ x : Fin N, st.label x = .outer → st'.label x = .outer := by
        intro x hx
        rw [hlbl']
        by_cases hxB : x ∈ Bnew.verts
        · exact hlbl'_in x hxB
        · rw [hlbl'_out x hxB]; exact hx
      have hex_in : ∃ v0 ∈ Bnew.verts, st.label v0 = .inner := by
        by_cases ha0 : a = 0
        · have hidx_lt : cycBases.length - 1 < cycBases.length := by omega
          have h1 := (hcyc_get (cycBases.length - 1) hidx_lt).2.2 (by omega)
          have hidx_eq : L + cycBases.length - (cycBases.length - 1) = L + 1 := by omega
          have hodd_i : (L + 1) % 2 = 1 := by omega
          have hlp := hcv.label_parity (L + 1) (by omega)
          simp only [hodd_i, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hlp
          have hs_last := hsubs_elem (cycBases.length - 1) hidx_lt (by omega)
          refine ⟨cycBases[cycBases.length - 1]'hidx_lt, ?_, ?_⟩
          · rw [hBnew_def, Blossom.verts_node, List.mem_flatMap]
            exact ⟨subs[cycBases.length - 1]'(by omega), List.getElem_mem (by omega),
              hs_last.2 ▸ (h.tops_valid _ hs_last.1).base_mem_verts⟩
          · rw [h1]; simp only [hidx_eq]; exact hlp
        · have h1_lt : 1 < cycBases.length := by omega
          have h1 := (hcyc_get 1 h1_lt).2.1 (by omega) (by omega)
          have hodd_i : (L + 1) % 2 = 1 := by omega
          have hlp := hcu.label_parity (L + 1) (by omega)
          simp only [hodd_i, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hlp
          have hs1 := hsubs_elem 1 h1_lt (by omega)
          refine ⟨cycBases[1]'h1_lt, ?_, ?_⟩
          · rw [hBnew_def, Blossom.verts_node, List.mem_flatMap]
            exact ⟨subs[1]'(by omega), List.getElem_mem (by omega),
              hs1.2 ▸ (h.tops_valid _ hs1.1).base_mem_verts⟩
          · rw [h1]; exact hlp
      obtain ⟨v0, hv0_Bnew, hv0_in⟩ := hex_in
      exact BlossomState.outerVertCount_lt hmono (by rw [hv0_in]; decide)
        (by rw [hlbl']; exact hlbl'_in v0 hv0_Bnew)
    have hnonouter_le : st'.nonOuterNodeCount ≤ st.nonOuterNodeCount := by
      apply BlossomState.nonOuterNodeCount_le_of_sum_le
      rw [htops', List.filter_cons]
      have hBnew_out : (st'.label Bnew.base != .outer) = false := by
        rw [hlbl', hlbl'_in Bnew.base hBnew_valid.base_mem_verts]; rfl
      simp only [hBnew_out, Bool.false_eq_true, ↓reduceIte]
      have hfilt_eq : restTops.filter (fun B => st'.label B.base != .outer) =
          restTops.filter (fun B => st.label B.base != .outer) := by
        apply List.filter_congr
        intro C hC
        rw [hlbl', hlbl'_out C.base (hdisj_rest_Bnew C hC C.base
          (h.tops_valid C (hrest_mem C hC).1).base_mem_verts)]
      rw [hfilt_eq]
      have hsub1 : (restTops.filter fun B => st.label B.base != .outer).Sublist
          (st.tops.filter fun B => st.label B.base != .outer) :=
        List.Sublist.filter _ List.filter_sublist
      exact (hsub1.map Blossom.nodeCount).sum_le_sum (fun _ _ => Nat.zero_le _)
    exact BlossomState.potential_lt_of_outer_lt houter_lt hnonouter_le
  -- unmatchedCount is preserved
  have hunm : st'.unmatchedCount = st.unmatchedCount := by
    have htops_len : st.tops.length = subs.length + restTops.length := by
      rw [htops_perm.length_eq, List.length_append]
    have htops'_len : st'.tops.length = 1 + restTops.length := by
      rw [htops', List.length_cons]; omega
    set remMatches := st.topMatches.filter fun e =>
      decide (e.1 ∈ cycTail) || decide (e.2 ∈ cycTail) with hrem_def
    have hm_split : topMatches'.length + remMatches.length = st.topMatches.length := by
      have hgen : ∀ (p : Fin N × Fin N → Bool) (M : List (Fin N × Fin N)),
          (M.filter fun e => !p e).length + (M.filter p).length = M.length := by
        intro p M; induction M with
        | nil => simp
        | cons e tl ih =>
          simp only [List.filter_cons, List.length_cons]; cases p e <;> simp <;> omega
      exact hgen _ st.topMatches
    have hrem_ep_perm : (endpoints remMatches).Perm cycTail := by
      have hnd_rem : (endpoints remMatches).Nodup :=
        (sublist_endpoints_of_sublist List.filter_sublist).nodup h.topMatches_nodup
      rw [List.perm_ext_iff_of_nodup hnd_rem hcycTail_nodup]
      intro x
      constructor
      · intro hx
        obtain ⟨e, he, rfl | rfl⟩ := mem_endpoints.mp hx
        · simp only [hrem_def, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at he
          rcases he.2 with h1 | h2
          · exact h1
          · exact (hmatch_closed e he.1).mpr h2
        · simp only [hrem_def, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at he
          rcases he.2 with h1 | h2
          · exact (hmatch_closed e he.1).mp h1
          · exact h2
      · intro hx
        obtain ⟨y, _, hmy⟩ := htail_partner x hx
        rcases hmy with hm | hm
        · exact mem_endpoints.mpr ⟨(x, y), by
            simp only [hrem_def, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨hm, Or.inl hx⟩, Or.inl rfl⟩
        · exact mem_endpoints.mpr ⟨(y, x), by
            simp only [hrem_def, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨hm, Or.inr hx⟩, Or.inr rfl⟩
    have hrem_len : 2 * remMatches.length = 2 * a + 2 * b := by
      have := hrem_ep_perm.length_eq
      rw [length_endpoints, hcycTail_def, List.length_append, List.length_reverse,
        htu_len, htv_len] at this
      exact this
    apply BlossomState.unmatchedCount_eq_of_sub
    rw [htm']
    have := h.two_mul_matches_le_tops
    omega
  -- Time bound
  have htime : (shrinkOp st u v).time ≤ 5 * (N * N) + 10 * N := by
    have hchu_le : chu.length ≤ N := hcu.length_le h
    have hchv_le : chv.length ≤ N := hcv.length_le h
    have htu_le : tu.length ≤ N := by rw [htu_def, List.length_drop]; omega
    have htv_le : tv.length ≤ N := by rw [htv_def, List.length_drop]; omega
    have hcycBases_le : cycBases.length ≤ N := by
      have h1 := (hcycBases_nodup.subperm (fun x hx => by
        obtain ⟨B, hB, hEq⟩ := hcyc_mem_tops x hx; exact List.mem_map.mpr ⟨B, hB, hEq⟩)).length_le
      rw [List.length_map] at h1
      exact Nat.le_trans h1 h.tops_length_le
    have hcycTail_le : cycTail.length ≤ N := by
      rw [hcycBases_def, List.length_cons] at hcycBases_le; omega
    have hverts_le : (subs.flatMap Blossom.verts).length ≤ N := by
      have h1 := (hsubs_verts_nodup.subperm (fun x _ => List.mem_finRange x)).length_le
      rwa [List.length_finRange] at h1
    simp only [shrinkOp, TimeM.time_bind, ← hown_def, hown_u, hown_v, ← hchu_def, ← hchv_def,
      ← hk_def, ← hL_def, hlca_getD, ← htu_def, ← htv_def, ← hcycTail_def, ← hcycBases_def,
      ← hsubs_def, buildShrinkLinks, TimeM.time_tick, TimeM.time_pure, fillVerts_time,
      Blossom.verts_node]
    have ht1 := computeOwner_time_le st.tops
    have htops_v : (st.tops.flatMap Blossom.verts).length = N := by
      rw [h.tops_partition.length_eq, List.length_finRange]
    have ht2 := traceChain_time_le st own Bu.base
    have ht3 := traceChain_time_le st own Bv.base
    have ht4 := commonPrefixLen_time_le chu chv
    have ht5 := lookupBlossoms_time_le cycBases st.tops
    have ht6 := filterOutBases_time_le cycBases st.tops
    have ht7 := filterOutMatches_time_le cycTail st.topMatches
    have htops_le := h.tops_length_le
    have hm_le : st.topMatches.length ≤ N := by have := h.two_mul_matches_le_tops; omega
    have hm1 : cycBases.length * st.tops.length ≤ N * N := Nat.mul_le_mul hcycBases_le htops_le
    have hm2 : st.tops.length * (cycBases.length + 1) ≤ N * N + N := by
      have := Nat.mul_le_mul htops_le (Nat.add_le_add_right hcycBases_le 1)
      have hmul : N * (N + 1) = N * N + N := Nat.mul_succ N N
      omega
    have hm3 : st.topMatches.length * (2 * cycTail.length + 1) ≤ 2 * (N * N) + N := by
      have := Nat.mul_le_mul hm_le (show 2 * cycTail.length + 1 ≤ 2 * N + 1 by omega)
      have hmul : N * (2 * N + 1) = 2 * (N * N) + N := by ring
      omega
    omega
  exact ⟨hinv', hpot, hunm, htime⟩

/-- `shrinkOp` preserves `BlossomInv` and `unmatchedCount`, and strictly decreases
`st.potential`. -/
theorem shrinkOp_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ a b, w a b = w b a) {st : BlossomState N} (h : BlossomInv w st)
    {u v : Fin N} {Bu Bv : Blossom N}
    (hBu : Bu ∈ st.tops) (hBv : Bv ∈ st.tops) (hne : Bu ≠ Bv)
    (hu : u ∈ Bu.verts) (hv : v ∈ Bv.verts)
    (hBu_out : st.label Bu.base = .outer) (hBv_out : st.label Bv.base = .outer)
    (htight : dualLHS st.y st.allOddSets u v = w u v)
    (hsame :
      let own := (computeOwner st.tops).ret
      let chu := (traceChain st own Bu.base).ret
      let chv := (traceChain st own Bv.base).ret
      ∀ (h1 : 0 < chu.length) (h2 : 0 < chv.length), chu[0]'h1 = chv[0]'h2) :
    let st' := (shrinkOp st u v).ret
    BlossomInv w st' ∧ st'.potential < st.potential ∧ st'.unmatchedCount = st.unmatchedCount :=
  let ⟨h1, h2, h3, _⟩ :=
    shrinkOp_spec_and_time hsymm h hBu hBv hne hu hv hBu_out hBv_out htight hsame
  ⟨h1, h2, h3⟩

/-- `shrinkOp` runs in `≤ 5 * (N * N) + 10 * N` ticks. -/
theorem shrinkOp_time_le {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ a b, w a b = w b a) {st : BlossomState N} (h : BlossomInv w st)
    {u v : Fin N} {Bu Bv : Blossom N}
    (hBu : Bu ∈ st.tops) (hBv : Bv ∈ st.tops) (hne : Bu ≠ Bv)
    (hu : u ∈ Bu.verts) (hv : v ∈ Bv.verts)
    (hBu_out : st.label Bu.base = .outer) (hBv_out : st.label Bv.base = .outer)
    (htight : dualLHS st.y st.allOddSets u v = w u v)
    (hsame :
      let own := (computeOwner st.tops).ret
      let chu := (traceChain st own Bu.base).ret
      let chv := (traceChain st own Bv.base).ret
      ∀ (h1 : 0 < chu.length) (h2 : 0 < chv.length), chu[0]'h1 = chv[0]'h2) :
    (shrinkOp st u v).time ≤ 5 * (N * N) + 10 * N :=
  (shrinkOp_spec_and_time hsymm h hBu hBv hne hu hv hBu_out hBv_out htight hsame).2.2.2

end Papers.arxiv_2407_08392
