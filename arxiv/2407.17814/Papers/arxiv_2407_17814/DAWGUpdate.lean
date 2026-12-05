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

public import Papers.arxiv_2407_17814.DAWGExtend
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Online Multi-String DAWG Update Correctness & Amortized Analysis (Theorem 2)

This module completes the proof of Blumer et al.'s (1987) online multi-string DAWG construction
(Theorem 2 of `arXiv:2407.17814`, `main.tex:548–554`) over finite
ordered alphabets `[LinearOrder α] [Fintype α]`.

As proved by `dawg_update_worst_case_edge_jump_counterexample` (`DAWGSlink.lean`), a single
length-1 insertion can increase `|E(DAWG)|` by `σ - 2`; here we establish the sharp **amortized**
bound using the nonnegative edge-slack potential
`dawgPotential S d = (8 * (Nat.log 2 σ + 1) + 2) * (3 * totalLen S - d.numEdges)`
combined with the per-string Blumer et al. (1987) Loop-3 potential `Φ₂(v) = |Long(slink²(v))|`.

## Main definitions

* `dawgPotential`: nonnegative edge-slack potential `(8 * (Nat.log 2 σ + 1) + 2) * (3 n - |E|)`.

## Main results

* `ConcreteDAWG.extendChar_spec`: single-character update preserves `ValidWith`, preserves
  `dawgLongOf` on all existing vertices `v < d.numNodes`, and satisfies the exact `Φ₂` + edge-delta
  step inequality across all five Blumer et al. subcases (A1, A2, B0, B1, B2).
* `ConcreteDAWG.insertString_spec`: full string insertion `S → S ++ [s]` preserves `ValidWith`,
  preserves `dawgLongOf` on all existing vertices, maps `endNode` to `endPos (S ++ [s]) s`,
  maintains `O(‖S ++ [s]‖)` space, and satisfies the amortized `O(|s| (log σ + 1))` bound.
* `theo_DAWG_update`: Theorem 2 (`theo:DAWG_update`, `main.tex:548–554`).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.DataStructure

section Helpers

/-- Equivalence between `iterSlink` and `Function.iterate` of `Option.bind d.slink`. -/
private theorem iterSlink_eq_iterate {α : Type} (d : ConcreteDAWG α) :
    ∀ (j : ℕ) (o : Option ℕ), iterSlink d j o = (fun x => x.bind d.slink)^[j] o
  | 0, o => by simp [iterSlink_zero]
  | j + 1, o => by rw [iterSlink_succ, Function.iterate_succ_apply, iterSlink_eq_iterate d j]

/-- Helper: if `iterSlink d 2 (some u) = some w₂`, then `d.slink2Len u = d.len w₂`. -/
private theorem slink2Len_eq_of_iter2 {α : Type} {d : ConcreteDAWG α} {u w₂ : ℕ}
    (h2 : iterSlink d 2 (some u) = some w₂) : d.slink2Len u = d.len w₂ := by
  rw [iterSlink_succ, Option.bind_some] at h2
  cases hsl1 : d.slink u with
  | none => rw [hsl1, iterSlink_none] at h2; simp at h2
  | some p1 =>
    rw [hsl1, iterSlink_succ, Option.bind_some, iterSlink_zero] at h2
    rw [ConcreteDAWG.slink2Len_some hsl1, ConcreteDAWG.slinkLen_some h2]

variable {α : Type} [LinearOrder α]

/-- Helper: if `iterSlink d k (some u) = some w` with `2 ≤ k`, then
`d.len w + (k - 2) ≤ d.slink2Len u`. -/
private theorem len_add_le_slink2Len {S : List (List α)} (hS : S ≠ []) {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {k u w : ℕ}
    (hu : u < d.numNodes) (hk2 : 2 ≤ k) (hk : iterSlink d k (some u) = some w) :
    d.len w + (k - 2) ≤ d.slink2Len u := by
  obtain ⟨w₂, _, h2, hle⟩ := iterSlink_some_of_le hS hV hu hk2 hk
  rwa [← slink2Len_eq_of_iter2 h2] at hle

/-- Helper: for `k ≥ 1` with `iterSlink d k (some u) = some p`, `d.slinkLen p ≤ d.slink2Len u`. -/
private theorem slinkLen_le_slink2Len_of_iter {S : List (List α)} (hS : S ≠ [])
    {d : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) {k u p : ℕ}
    (hu : u < d.numNodes) (hk1 : 1 ≤ k) (hk : iterSlink d k (some u) = some p) :
    d.slinkLen p ≤ d.slink2Len u := by
  cases hsl : d.slink p with
  | none => rw [ConcreteDAWG.slinkLen_none hsl]; exact Nat.zero_le _
  | some sp =>
    rw [ConcreteDAWG.slinkLen_some hsl]
    have hkp1 : iterSlink d (k + 1) (some u) = some sp := by
      rw [iterSlink_add, hk, iterSlink_succ, Option.bind_some, hsl, iterSlink_zero]
    have h := len_add_le_slink2Len hS hV hu (by omega) hkp1
    omega

/-- Helper: in Loop 1, the visited set `∃ j < k₁, iterSlink d j (some last) = some u` coincides
with `φ last ⊆ φ u ∧ BTree.lookup a (d.trans u) = none`. -/
private theorem loop1_visited_iff {S : List (List α)} (hS : S ≠ [])
    {d : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ)
    {last k₁ : ℕ} {a : α} {stopOpt : Option ℕ} (hlast : last < d.numNodes)
    (hstop : stopOpt = iterSlink d k₁ (some last))
    (hvis : ∀ x, (∃ j < k₁, iterSlink d j (some last) = some x) →
      x < d.numNodes ∧ BTree.lookup a (d.trans x) = none)
    (hstop_some : ∀ pNode, stopOpt = some pNode →
      pNode < d.numNodes ∧ (BTree.lookup a (d.trans pNode)).isSome) :
    ∀ u < d.numNodes,
      (∃ j < k₁, iterSlink d j (some last) = some u) ↔
        φ last ⊆ φ u ∧ BTree.lookup a (d.trans u) = none := by
  intro u hu
  constructor
  · intro hx
    obtain ⟨j, hj, hjeq⟩ := hx
    exact ⟨(iterSlink_subset hS hV hlast hjeq).2, (hvis u ⟨j, hj, hjeq⟩).2⟩
  · rintro ⟨hsub, hnone⟩
    obtain ⟨j, _, hjeq⟩ := (hV.slink_reach_iff_subset hS hlast hu).mp hsub
    rw [← iterSlink_eq_iterate] at hjeq
    by_cases hlt : j < k₁
    · exact ⟨j, hlt, hjeq⟩
    · have hge : k₁ ≤ j := by omega
      have hsplit : j = k₁ + (j - k₁) := by omega
      rw [hsplit, iterSlink_add, ← hstop] at hjeq
      cases hst : stopOpt with
      | none => rw [hst, iterSlink_none] at hjeq; simp at hjeq
      | some pNode =>
        rw [hst] at hjeq
        obtain ⟨hpNode, hsome⟩ := hstop_some pNode hst
        obtain ⟨q0, hq0⟩ := Option.isSome_iff_exists.mp hsome
        have hsub_pu := (iterSlink_subset hS hV hpNode hjeq).2
        obtain ⟨r, _, hlk_r, _⟩ := trans_of_subset hS hV hpNode hu hsub_pu hq0
        rw [hnone] at hlk_r; simp at hlk_r

/-- Helper: in Loop 3, the redirected set `∃ j < r, iterSlink d j (some uA) = some u` coincides
with `φ uA ⊆ φ u ∧ BTree.lookup a (d.trans u) = some q`. -/
private theorem loop3_visited_iff {S : List (List α)} (hS : S ≠ [])
    {d : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ)
    {uA q r : ℕ} {a : α} (huA : uA < d.numNodes) (hq : q < d.numNodes)
    (huA_q : BTree.lookup a (d.trans uA) = some q)
    (hvis : ∀ x, (∃ j < r, iterSlink d j (some uA) = some x) →
      x < d.numNodes ∧ BTree.lookup a (d.trans x) = some q)
    (hstop : ∀ w, iterSlink d r (some uA) = some w →
      w < d.numNodes ∧ BTree.lookup a (d.trans w) ≠ some q) :
    ∀ u < d.numNodes,
      (∃ j < r, iterSlink d j (some uA) = some u) ↔
        φ uA ⊆ φ u ∧ BTree.lookup a (d.trans u) = some q := by
  intro u hu
  constructor
  · intro hx
    obtain ⟨j, hj, hjeq⟩ := hx
    exact ⟨(iterSlink_subset hS hV huA hjeq).2, (hvis u ⟨j, hj, hjeq⟩).2⟩
  · rintro ⟨hsub, hlk_u⟩
    obtain ⟨j, _, hjeq⟩ := (hV.slink_reach_iff_subset hS huA hu).mp hsub
    rw [← iterSlink_eq_iterate] at hjeq
    by_cases hlt : j < r
    · exact ⟨j, hlt, hjeq⟩
    · have hge : r ≤ j := by omega
      have hsplit : j = r + (j - r) := by omega
      rw [hsplit, iterSlink_add] at hjeq
      cases hst : iterSlink d r (some uA) with
      | none => rw [hst, iterSlink_none] at hjeq; simp at hjeq
      | some w =>
        rw [hst] at hjeq
        obtain ⟨hw, hw_ne⟩ := hstop w hst
        have hsub_uAw := (iterSlink_subset hS hV huA hst).2
        have hsub_wu := (iterSlink_subset hS hV hw hjeq).2
        obtain ⟨rw1, hrw1, hlk_w, hsub_qr⟩ := trans_of_subset hS hV huA hw hsub_uAw huA_q
        obtain ⟨ru1, hru1, hlk_u', hsub_rq⟩ := trans_of_subset hS hV hw hu hsub_wu hlk_w
        have hru_eq : ru1 = q := Option.some.inj (hlk_u'.symm.trans hlk_u)
        subst ru1
        have hrw_eq : rw1 = q := hV.φ_inj rw1 hrw1 q hq (Finset.Subset.antisymm hsub_rq hsub_qr)
        exact absurd (hrw_eq ▸ hlk_w) hw_ne

end Helpers

section AmortizedUpdate

variable {α : Type} [LinearOrder α] [Fintype α]

/-- Single-character online multi-string DAWG update (`ConcreteDAWG.extendChar`):
preserves `ValidWith`, preserves `dawgLongOf` on all existing vertices `v < d.numNodes`, advances
`last` to `endPos S' (p ++ [a])`, and satisfies the Blumer et al. (1987) Loop-3 potential bound
`redir + d'.slink2Len newLast ≤ d.slink2Len last + 4` and exact operation-count bound. -/
theorem ConcreteDAWG.extendChar_spec {S_prev : List (List α)} {p : List α} (a : α)
    {d : ConcreteDAWG α} {φ : ℕ → Finset (ℕ × ℕ)} {last : ℕ}
    (hV : d.ValidWith (S_prev ++ [p]) φ)
    (hlast : last < d.numNodes) (hφlast : φ last = endPos (S_prev ++ [p]) p) :
    let S := S_prev ++ [p]
    let S' := S_prev ++ [p ++ [a]]
    let (d', newLast, redir, stepCost) := d.extendChar last a
    let L := Nat.log 2 (Fintype.card α) + 1
    d.numNodes ≤ d'.numNodes ∧
    d.numEdges ≤ d'.numEdges ∧
    ∃ φ',
      d'.ValidWith S' φ' ∧
      (∀ v < d.numNodes, dawgLongOf S' (φ' v) = dawgLongOf S (φ v)) ∧
      newLast < d'.numNodes ∧
      φ' newLast = endPos S' (p ++ [a]) ∧
      redir + d'.slink2Len newLast ≤ d.slink2Len last + 4 ∧
      stepCost ≤ (d'.numEdges - d.numEdges) * (8 * L + 2) + redir * (8 * L + 2) + (16 * L + 9) := by
  intro S S'
  have hS_ne : S ≠ [] := by simp [S]
  have hS'_ne : S' ≠ [] := by simp [S']
  have hp_sub : IsSubstr S p := isSubstr_of_infix (by simp [S]) List.infix_rfl
  have hp_long : dawgLong S p = p := (obs_LPT hS_ne (by simp [S]) List.prefix_rfl).symm
  have hlen_last : d.len last = p.length := by
    rw [hV.len_eq last hlast, hφlast, dawgLongOf_endPos hp_sub, hp_long]
  have hsum_d : ∑ v ∈ Finset.range d.numNodes, (d.trans v).size = d.numEdges := by
    rw [hV.numEdges_eq]
    exact ConcreteDAWG.sum_trans_size_eq_card_dawgEdges
      hV.φ_inj hV.φ_surj hV.trans_wf hV.trans_spec
  set L := Nat.log 2 (Fintype.card α) + 1
  have hq0Cost : (BTree.lookupQ a (d.trans last)).countQueries BTree.orderOracle ≤ 4 * L :=
    btree_lookupQ_cost_le (hV.trans_wf last hlast) a
  cases hlk0 : BTree.lookup a (d.trans last) with
  | some q =>
    rw [ConcreteDAWG.extendChar_some hlk0]
    dsimp only
    obtain ⟨hq, hpa_sub, hpa_ep⟩ := lookup_some_endPos hS_ne hV hlast hlk0 hφlast.symm
    have hq_edge : (φ last, a, φ q) ∈ dawgEdges S := ((hV.trans_spec last hlast a q).mp hlk0).2
    have hq_ge : d.len last + 1 ≤ d.len q := by
      have h := dawgEdge_length_le hq_edge
      rwa [← hV.len_eq last hlast, ← hV.len_eq q hq] at h
    have hpa_len : (p ++ [a]).length = p.length + 1 := by simp
    have hpa_max : ∀ z, IsSubstr S z → z <:+ p ++ [a] → z.length ≤ (p ++ [a]).length :=
      fun z _ hs => hs.length_le
    by_cases hprim : d.len q = d.len last + 1
    · -- **Subcase A1**: primary edge `(last, a, q)` already exists; zero edits.
      simp only [hprim, ↓reduceIte]
      have hno_split : (dawgLong S (p ++ [a])).length = (p ++ [a]).length := by
        have h1 := hV.len_eq q hq
        rw [← hpa_ep, dawgLongOf_endPos hpa_sub] at h1
        omega
      have hres := validWith_extend_noSplit hV hpa_sub List.suffix_rfl hpa_max hq hpa_ep.symm
        hno_split false (by change false = true ↔ ¬ IsSubstr S (p ++ [a]); simp [hpa_sub])
        (by simp) (fun _ _ => rfl) (by simp)
        (fun _ _ => rfl) (by simp) hV.trans_wf (by simp) (fun _ _ _ => by simp) hsum_d.symm
      obtain ⟨hV', hlong'⟩ := hres
      refine ⟨le_rfl, le_rfl, _, hV', hlong', hq, ?_, ?_, ?_⟩
      · simp only [hq, ↓reduceIte]
        rw [hpa_ep.symm]
        simp only [show endPos (S_prev ++ [p]) (p ++ [a]) ⊆ endPos S (p ++ [a]) from
          Finset.Subset.rfl, ↓reduceIte]
        rw [show S' = S_prev ++ [p ++ [a]] from rfl, endPos_extendChar]
        simp only [List.suffix_rfl, ↓reduceIte]; rfl
      · have h1 := slink2Len_edge_le hS_ne hV hlast hlk0; omega
      · omega
    · -- **Subcase A2**: secondary edge `(last, a, q)` already exists; clone `q` and redirect.
      simp only [hprim, ↓reduceIte]
      have hq_gt : d.len last + 1 < d.len q := by omega
      have hsplit : (p ++ [a]).length < (dawgLong S (p ++ [a])).length := by
        have h1 := hV.len_eq q hq
        rw [← hpa_ep, dawgLongOf_endPos hpa_sub] at h1
        omega
      have hcl_sp := d.cloneNode_spec q (d.len last + 1)
      rcases hcl : d.cloneNode q (d.len last + 1) with ⟨d1, clone, copyCost⟩
      rw [hcl] at hcl_sp; dsimp only at hcl_sp ⊢
      obtain ⟨hcl_eq, hd1_num, hd1_ed, hd1_copy, hd1_len, hd1_sl, hd1_tr⟩ := hcl_sp
      have hd1_wf : ∀ x < d1.numNodes, BTree.IsWF 2 (d1.trans x) := by
        intro x hx; rw [hd1_tr x]; split_ifs
        · exact hV.trans_wf q hq
        · exact hV.trans_wf x (by omega)
      have hd1_sum : ∑ v ∈ Finset.range d1.numNodes, (d1.trans v).size = d1.numEdges := by
        rw [hd1_num, Finset.sum_range_succ, hd1_tr d.numNodes]
        simp only [↓reduceIte]
        have hrest : ∑ v ∈ Finset.range d.numNodes, (d1.trans v).size =
            ∑ v ∈ Finset.range d.numNodes, (d.trans v).size := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : v ≠ d.numNodes := Nat.ne_of_lt (Finset.mem_range.mp hv)
          rw [hd1_tr v]; simp [hne]
        rw [hrest, hsum_d, hd1_ed]
      have hred := redirectEdgesAux_spec hS_ne hV a q clone hq d.numNodes d1 (some last) 0 0
        (by omega) (fun x hx => by rw [hd1_len x]; simp [Nat.ne_of_lt hx])
        (fun x hx hxq => by rw [hd1_sl x]; simp [Nat.ne_of_lt hx, hxq])
        hd1_wf (fun u hu => by
          have hueq : u = last := Option.some.inj hu.symm; subst u
          exact ⟨hlast, Nat.lt_of_succ_lt hq_gt, slinkRank_le_numNodes d last,
            fun x hx _ => by rw [hd1_tr x]; simp [Nat.ne_of_lt hx]⟩)
      rcases hrcall : ConcreteDAWG.redirectEdgesAux a q clone d.numNodes d1 (some last) 0 0 with
        ⟨d2, redir, rCost⟩
      rw [hrcall] at hred
      dsimp only at hred ⊢
      obtain ⟨_, hd2_num, hd2_len, hd2_sl, hd2_ed, hrCost, hwf2, hvis2, hnvis2, hstop2,
        hsome_j2, hd2_sum⟩ := hred
      simp only [Nat.sub_zero, Nat.zero_add] at hrCost hvis2 hnvis2 hstop2 hsome_j2
      have hvis_iff := loop3_visited_iff hS_ne hV hlast hq hlk0
        (fun x hx => ⟨(hvis2 x hx).1, (hvis2 x hx).2.1⟩) hstop2
      have hV2_res := validWith_extend_split hV hpa_sub List.suffix_rfl hpa_max hq hpa_ep.symm
        hsplit hlast (by rw [hφlast, dawgLongOf_endPos hp_sub, hp_long])
        false (by change false = true ↔ ¬ IsSubstr S (p ++ [a]); simp [hpa_sub])
        clone (by simp [hcl_eq]) (by omega)
        (fun v hv => by rw [hd2_len, hd1_len v]; simp [Nat.ne_of_lt hv]) (by simp)
        (by rw [hd2_len, hcl_eq, hd1_len d.numNodes]; simp [hlen_last])
        (fun v hv hvq => by rw [hd2_sl, hd1_sl v]; simp [Nat.ne_of_lt hv, hvq])
        (by rw [hd2_sl, hd1_sl q]; simp [Nat.ne_of_lt hq, hcl_eq])
        (by rw [hd2_sl, hcl_eq, hd1_sl d.numNodes]; simp) (by simp)
        (fun v hv => hwf2 v (hd1_wf v (hd2_num ▸ hv))) (by simp)
        (fun b => by
          simp only [Bool.false_eq_true, false_and, ↓reduceIte]
          have hnc : ¬ (∃ j < redir, iterSlink d j (some last) = some clone) := by
            rintro ⟨j, hj, hjeq⟩; have := (hvis2 clone ⟨j, hj, hjeq⟩).1; omega
          rw [hnvis2 clone hnc, hcl_eq, hd1_tr d.numNodes]; simp)
        (fun u hu b => by
          simp only [Bool.false_eq_true, false_and, ↓reduceIte]
          by_cases hcond : b = a ∧ φ last ⊆ φ u ∧ BTree.lookup a (d.trans u) = some q
          · obtain ⟨rfl, hsub_lu, hlk_q⟩ := hcond
            simp only [hsub_lu, hlk_q, and_self, ↓reduceIte]
            have hv := (hvis_iff u hu).mpr ⟨hsub_lu, hlk_q⟩
            rw [(hvis2 u hv).2.2, BTree.lookup_insert (hV.trans_wf u hu) b b clone]; simp
          · simp only [hcond, ↓reduceIte]
            by_cases hvis_u : ∃ j < redir, iterSlink d j (some last) = some u
            · have hba : b ≠ a := by
                intro hba; subst hba
                exact hcond ⟨rfl, (hvis_iff u hu).mp hvis_u⟩
              rw [(hvis2 u hvis_u).2.2, BTree.lookup_insert (hV.trans_wf u hu) a b clone]
              simp [hba]
            · rw [hnvis2 u hvis_u, hd1_tr u]; simp [Nat.ne_of_lt hu])
        (by rw [hd2_sum, hd1_sum, ← hd2_ed])
      obtain ⟨hV', hlong'⟩ := hV2_res
      have hs2_clone : d2.slink2Len clone = d.slink2Len q := by
        have hsl_c : d2.slink clone = d.slink q := by
          rw [hd2_sl, hcl_eq, hd1_sl d.numNodes]; simp only [↓reduceIte]
        cases hslq : d.slink q with
        | none =>
          rw [ConcreteDAWG.slink2Len_none (hsl_c.trans hslq), ConcreteDAWG.slink2Len_none hslq]
        | some p1 =>
          rw [ConcreteDAWG.slink2Len_some (hsl_c.trans hslq), ConcreteDAWG.slink2Len_some hslq]
          obtain ⟨hp1, hlt1⟩ := hV.slink_len_lt hS_ne hq hslq
          have hp1_ne_q : p1 ≠ q := fun h => by subst h; omega
          have hsl_p1 : d2.slink p1 = d.slink p1 := by
            rw [hd2_sl, hd1_sl p1]; simp only [Nat.ne_of_lt hp1, hp1_ne_q, ↓reduceIte]
          cases hslp1 : d.slink p1 with
          | none =>
            rw [ConcreteDAWG.slinkLen_none (hsl_p1.trans hslp1), ConcreteDAWG.slinkLen_none hslp1]
          | some p2 =>
            rw [ConcreteDAWG.slinkLen_some (hsl_p1.trans hslp1), ConcreteDAWG.slinkLen_some hslp1]
            have hp2 := (hV.slink_len_lt hS_ne hp1 hslp1).1
            rw [hd2_len, hd1_len p2]; simp [Nat.ne_of_lt hp2]
      have hphi2 : redir + d2.slink2Len clone ≤ d.slink2Len last + 4 := by
        rw [hs2_clone]
        by_cases hr2 : redir ≤ 2
        · have h1 := slink2Len_edge_le hS_ne hV hlast hlk0; omega
        · obtain ⟨uLast, hul⟩ := hsome_j2 (redir - 1) (by omega)
          have huLast_vis : ∃ j < redir, iterSlink d j (some last) = some uLast :=
            ⟨redir - 1, by omega, hul⟩
          obtain ⟨huLast, hlk_uL, _⟩ := hvis2 uLast huLast_vis
          have h1 := len_add_le_slink2Len hS_ne hV hlast (by omega) hul
          have h2 := slink2Len_le_slinkLen hS_ne hV hq
          have h3 := slinkLen_edge_le hS_ne hV huLast hlk_uL
          have h4 := slinkLen_le_len hS_ne hV huLast
          omega
      refine ⟨by omega, by omega, _, hV', hlong', by omega, ?_, hphi2, ?_⟩
      · rw [hcl_eq]; simp only [Nat.lt_irrefl, ↓reduceIte]
        rw [show S' = S_prev ++ [p ++ [a]] from rfl, endPos_extendChar]
        simp only [List.suffix_rfl, ↓reduceIte]
      · rw [hd2_ed, hd1_ed, Nat.add_sub_cancel_left]
        change copyCost = (d.trans q).size * (4 * L + 1) + 1 at hd1_copy
        rw [hd1_copy]
        change rCost ≤ redir * (8 * L + 2) + (4 * L + 1) at hrCost
        have hmul : (d.trans q).size * (4 * L + 1) ≤ (d.trans q).size * (8 * L + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
  | none =>
    -- **Case B**: `p ++ [a] ∉ Substr S`; allocate `cur = d.numNodes`, run Loop 1, dispatch.
    rw [ConcreteDAWG.extendChar_none hlk0]
    dsimp only
    have hpa_new : ¬ IsSubstr S (p ++ [a]) :=
      (lookup_none_iff_not_substr_append hS_ne hV hlast hp_sub hφlast.symm).mp hlk0
    set cur := d.numNodes
    set d0 : ConcreteDAWG α := {
      numNodes := cur + 1
      len := fun x => if x = cur then d.len last + 1 else d.len x
      slink := fun x => if x = cur then some 0 else d.slink x
      trans := fun x => if x = cur then .leaf else d.trans x
      numEdges := d.numEdges
    }
    have hd0_wf : ∀ x < d0.numNodes, BTree.IsWF 2 (d0.trans x) := by
      intro x hx
      simp only [d0] at hx
      by_cases hxc : x = cur
      · subst hxc; simp only [d0, ↓reduceIte]; exact btree_isWF_leaf
      · simp only [d0, hxc, ↓reduceIte]; exact hV.trans_wf x (by omega)
    have hd0_sum : ∑ v ∈ Finset.range d0.numNodes, (d0.trans v).size = d0.numEdges := by
      change ∑ v ∈ Finset.range (d.numNodes + 1), (d0.trans v).size = d.numEdges
      rw [Finset.sum_range_succ]
      have hcur_sz : (d0.trans d.numNodes).size = 0 := by simp [d0, cur, BTree.size_leaf]
      have hrest : ∑ v ∈ Finset.range d.numNodes, (d0.trans v).size =
          ∑ v ∈ Finset.range d.numNodes, (d.trans v).size := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ cur := Nat.ne_of_lt (Finset.mem_range.mp hv)
        simp [d0, hne]
      rw [hrest, hcur_sz, Nat.add_zero, hsum_d]
    have hadd := addNewEdgesAux_spec hS_ne hV a cur le_rfl d.numNodes d0 (some last) 0 0
      rfl (fun x hx => by simp [d0, cur, Nat.ne_of_lt hx])
      (fun x hx => by simp [d0, cur, Nat.ne_of_lt hx]) hd0_wf
      (fun u hu => by
        have hueq : u = last := Option.some.inj hu.symm; subst u
        exact ⟨hlast, slinkRank_le_numNodes d last,
          fun x hx _ => by simp [d0, cur, Nat.ne_of_lt hx]⟩)
    rcases hacall : ConcreteDAWG.addNewEdgesAux a cur d.numNodes d0 (some last) 0 0 with
      ⟨d1, stopOpt, k1, aCost⟩
    rw [hacall] at hadd
    dsimp only at hadd ⊢
    obtain ⟨_, hd1_num, hd1_len, hd1_sl, hd1_ed, haCost, hstop1, hwf1, hvis1, hnvis1, hst1,
      hd1_sum⟩ := hadd
    simp only [Nat.sub_zero, Nat.zero_add] at haCost hstop1 hvis1 hnvis1 hd1_ed hd1_sum
    change aCost ≤ k1 * (8 * L + 2) + (4 * L + 1) at haCost
    have hvis1_iff := loop1_visited_iff hS_ne hV hlast hstop1
      (fun x hx => ⟨(hvis1 x hx).1, (hvis1 x hx).2.1⟩) hst1
    have hd1_tr_cur : d1.trans cur = .leaf := by
      have hnc : ¬ (∃ j < k1, iterSlink d j (some last) = some cur) := by
        rintro ⟨j, hj, hjeq⟩; have := (hvis1 cur ⟨j, hj, hjeq⟩).1; omega
      rw [hnvis1 cur hnc]; simp [d0]
    have hd1_lk_old : ∀ u < d.numNodes, ∀ b,
        BTree.lookup b (d1.trans u) =
          if b = a ∧ endPos S p ⊆ φ u ∧ BTree.lookup a (d.trans u) = none then
            some cur
          else BTree.lookup b (d.trans u) := by
      intro u hu b
      by_cases hcond : b = a ∧ endPos S p ⊆ φ u ∧ BTree.lookup a (d.trans u) = none
      · obtain ⟨rfl, hsub_pu, hnone⟩ := hcond
        simp only [hsub_pu, hnone, and_self, ↓reduceIte]
        have hv := (hvis1_iff u hu).mpr ⟨hφlast.symm ▸ hsub_pu, hnone⟩
        rw [(hvis1 u hv).2.2, BTree.lookup_insert (hV.trans_wf u hu) b b cur]
        simp
      · simp only [hcond, ↓reduceIte]
        by_cases hvis_u : ∃ j < k1, iterSlink d j (some last) = some u
        · have hba : b ≠ a := by
            intro hba; subst hba
            have h1 := (hvis1_iff u hu).mp hvis_u
            exact hcond ⟨rfl, hφlast ▸ h1.1, h1.2⟩
          rw [(hvis1 u hvis_u).2.2, BTree.lookup_insert (hV.trans_wf u hu) a b cur]
          simp [hba]
        · rw [hnvis1 u hvis_u]; simp [d0, cur, Nat.ne_of_lt hu]
    cases hst_eq : stopOpt with
    | none =>
      -- **Subcase B0**: walked past root `0`; `y = []`, `q = 0`, `slink[cur] = some 0`.
      dsimp only
      have hy_max0 : ∀ z, IsSubstr S z → z <:+ p ++ [a] → z.length ≤ ([] : List α).length := by
        intro z hz hsuf
        by_cases hz0 : z = []
        · simp [hz0]
        · exfalso
          cases hzr : z.reverse with
          | nil => exact hz0 (List.reverse_eq_nil_iff.mp hzr)
          | cons b revInit =>
            have hz_eq : z = revInit.reverse ++ [b] := by
              have h := congrArg List.reverse hzr; simpa using h
            rw [hz_eq] at hsuf hz
            rcases hsuf with ⟨pref, hpref⟩
            rw [← List.append_assoc] at hpref
            have hba : b = a := List.singleton_inj.mp (List.append_inj_right' hpref rfl)
            subst hba
            have hx_suf : revInit.reverse <:+ p := ⟨pref, List.append_inj_left' hpref rfl⟩
            have hx_sub : IsSubstr S revInit.reverse :=
              isSubstr_of_infix (by simp [S]) hx_suf.isInfix
            obtain ⟨u, hu, hφu⟩ := hV.φ_surj (endPos S revInit.reverse)
              (mem_dawgNodes_iff.mpr ⟨_, hx_sub, rfl⟩)
            have hsub_lu : φ last ⊆ φ u :=
              hφlast.symm ▸ hφu.symm ▸ endPos_subset_of_suffix hx_suf
            obtain ⟨j, _, hjeq⟩ := (hV.slink_reach_iff_subset hS_ne hlast hu).mp hsub_lu
            rw [← iterSlink_eq_iterate] at hjeq
            have hj_lt : j < k1 := by
              by_contra hge
              have hsp : j = k1 + (j - k1) := by omega
              rw [hsp, iterSlink_add, ← hstop1, hst_eq, iterSlink_none] at hjeq
              simp at hjeq
            have hnone := (hvis1 u ⟨j, hj_lt, hjeq⟩).2.1
            exact absurd hz
              ((lookup_none_iff_not_substr_append hS_ne hV hu hx_sub hφu.symm).mp hnone)
      have hno_split0 : (dawgLong S []).length = ([] : List α).length := by
        rw [dawgLong_nil hS_ne]
      have hV1_res := validWith_extend_noSplit hV (isSubstr_nil S) List.nil_suffix hy_max0
        hV.numNodes_pos hV.root_eq hno_split0 true
        (by change true = true ↔ ¬ IsSubstr S (p ++ [a]); simp [hpa_new])
        (by simp [hd1_num, d0, cur])
        (fun v hv => by rw [hd1_len]; simp [d0, cur, Nat.ne_of_lt hv])
        (fun _ => by rw [hd1_len]; simp [d0, cur, hlen_last])
        (fun v hv => by rw [hd1_sl]; simp [d0, cur, Nat.ne_of_lt hv])
        (fun _ => by rw [hd1_sl]; simp [d0, cur])
        (fun v hv => hwf1 v (hd0_wf v (hd1_num ▸ hv)))
        (fun _ => hd1_tr_cur)
        (fun u hu b => by simpa using hd1_lk_old u hu b)
        (by rw [hd1_sum, hd0_sum, ← hd1_ed])
      obtain ⟨hV', hlong'⟩ := hV1_res
      have hs2_cur : d1.slink2Len cur = 0 := by
        have hsl_cur : d1.slink cur = some 0 := by rw [hd1_sl]; simp [d0]
        have hsl_0 : d1.slink 0 = none := by
          rw [hd1_sl]; simp [d0, cur, Nat.ne_of_lt hV.numNodes_pos, hV.slink_root]
        rw [ConcreteDAWG.slink2Len_some hsl_cur, ConcreteDAWG.slinkLen_none hsl_0]
      refine ⟨by rw [hd1_num]; simp [d0, cur], by rw [hd1_ed]; simp [d0], _, hV', hlong',
        by rw [hd1_num]; simp [d0, cur], ?_, ?_, ?_⟩
      · simp only [cur, Nat.lt_irrefl, ↓reduceIte]
        exact (new_class_spec (isSubstr_nil S) List.nil_suffix hy_max0 hpa_new).2.1.symm
      · rw [hs2_cur]; omega
      · rw [hd1_ed, show d0.numEdges = d.numEdges from rfl, Nat.add_sub_cancel_left]; omega
    | some pNode =>
      dsimp only
      obtain ⟨hpNode, hpSome⟩ := hst1 pNode hst_eq
      obtain ⟨q, hlk_pq⟩ := Option.isSome_iff_exists.mp hpSome
      have hk1_pos : 1 ≤ k1 := by
        by_contra hk0
        have hk0' : k1 = 0 := by omega
        rw [hk0', iterSlink_zero, hst_eq, Option.some.injEq] at hstop1
        subst hstop1; rw [hlk0] at hlk_pq; simp at hlk_pq
      have hpNode_sub : φ last ⊆ φ pNode :=
        (iterSlink_subset hS_ne hV hlast (hst_eq ▸ hstop1).symm).2
      have hpNode_tr : BTree.lookup a (d1.trans pNode) = some q := by
        rw [hd1_lk_old pNode hpNode a]
        simp [hlk_pq]
      obtain ⟨hq, he_pq⟩ := (hV.trans_spec pNode hpNode a q).mp hlk_pq
      have hq_ge : d.len pNode + 1 ≤ d.len q := by
        have h := dawgEdge_length_le he_pq
        rwa [← hV.len_eq pNode hpNode, ← hV.len_eq q hq] at h
      let y := dawgLongOf S (φ pNode) ++ [a]
      have hLp_ep : endPos S (dawgLongOf S (φ pNode)) = φ pNode := by
        obtain ⟨x, hx, hφx⟩ := mem_dawgNodes_iff.mp (hV.φ_mem pNode hpNode)
        rw [← hφx, dawgLongOf_endPos hx]
        exact (mem_dawgClass_iff.mp (dawgLong_mem_class hx)).2
      obtain ⟨_, hy_sub, hy_ep⟩ := lookup_some_endPos hS_ne hV hpNode hlk_pq hLp_ep
      have hLp_suf : dawgLongOf S (φ pNode) <:+ p :=
        (last_subset_iff_suffix_p hV hlast hpNode hφlast).mp hpNode_sub
      have hy_suf : y <:+ p ++ [a] := by
        rcases hLp_suf with ⟨pref, hp⟩
        exact ⟨pref, by simp only [y]; rw [← hp, List.append_assoc]⟩
      have hy_len : y.length = d.len pNode + 1 := by
        simp [y, hV.len_eq pNode hpNode, S]
      have hy_max : ∀ z, IsSubstr S z → z <:+ p ++ [a] → z.length ≤ y.length := by
        intro z hz hsuf
        by_contra hgt
        push Not at hgt
        cases hzr : z.reverse with
        | nil =>
          have hz0 : z = [] := List.reverse_eq_nil_iff.mp hzr
          simp [hz0] at hgt
        | cons b revInit =>
          have hz_eq : z = revInit.reverse ++ [b] := by
            have h := congrArg List.reverse hzr; simpa using h
          rw [hz_eq] at hsuf hz hgt
          rcases hsuf with ⟨pref, hpref⟩
          rw [← List.append_assoc] at hpref
          have hba : b = a := List.singleton_inj.mp (List.append_inj_right' hpref rfl)
          subst hba
          have hx_suf : revInit.reverse <:+ p := ⟨pref, List.append_inj_left' hpref rfl⟩
          have hx_sub : IsSubstr S revInit.reverse :=
            isSubstr_of_infix (by simp [S]) hx_suf.isInfix
          obtain ⟨u, hu, hφu⟩ := hV.φ_surj (endPos S revInit.reverse)
            (mem_dawgNodes_iff.mpr ⟨_, hx_sub, rfl⟩)
          have hsub_lu : φ last ⊆ φ u :=
            hφlast.symm ▸ hφu.symm ▸ endPos_subset_of_suffix hx_suf
          obtain ⟨j, _, hjeq⟩ := (hV.slink_reach_iff_subset hS_ne hlast hu).mp hsub_lu
          rw [← iterSlink_eq_iterate] at hjeq
          have hj_ge : k1 ≤ j := by
            by_contra hj_lt
            have hnone := (hvis1 u ⟨j, by omega, hjeq⟩).2.1
            exact absurd hz
              ((lookup_none_iff_not_substr_append hS_ne hV hu hx_sub hφu.symm).mp hnone)
          have hsp : j = k1 + (j - k1) := by omega
          rw [hsp, iterSlink_add, ← hstop1, hst_eq] at hjeq
          have hsub_pu := (iterSlink_subset hS_ne hV hpNode hjeq).2
          have hlen_u := slink_mono_of_subset hS_ne hV hpNode hu hsub_pu
          have hrx_le : revInit.reverse.length ≤ d.len u := by
            rw [hV.len_eq u hu, show S_prev ++ [p] = S from rfl, hφu, dawgLongOf_endPos hx_sub]
            exact length_le_dawgLong hx_sub rfl
          simp only [List.length_append, List.length_singleton] at hgt
          omega
      have hqpCost : (BTree.lookupQ a (d1.trans pNode)).countQueries BTree.orderOracle ≤ 4 * L :=
        btree_lookupQ_cost_le (hwf1 pNode (hd0_wf pNode (by simp [d0, cur]; omega))) a
      simp only [hpNode_tr]
      have hd1_len_q : d1.len q = d.len q := by rw [hd1_len]; simp [d0, cur, Nat.ne_of_lt hq]
      have hd1_len_p : d1.len pNode = d.len pNode := by
        rw [hd1_len]; simp [d0, cur, Nat.ne_of_lt hpNode]
      rw [hd1_len_q, hd1_len_p]
      by_cases hprim : d.len q = d.len pNode + 1
      · -- **Subcase B1**: primary edge `(pNode, a, q)`; set `slink[cur] := some q`.
        simp only [hprim, ↓reduceIte]
        have hno_split : (dawgLong S y).length = y.length := by
          have h1 := hV.len_eq q hq
          rw [show S_prev ++ [p] = S from rfl, ← hy_ep, dawgLongOf_endPos hy_sub] at h1
          dsimp only [y] at h1 hy_len ⊢
          omega
        set d2 : ConcreteDAWG α := {
          d1 with slink := fun x => if x = cur then some q else d1.slink x
        }
        have hV2_res := validWith_extend_noSplit (d' := d2) hV hy_sub hy_suf hy_max hq hy_ep.symm
          hno_split true (by change true = true ↔ ¬ IsSubstr S (p ++ [a]); simp [hpa_new])
          (by change d1.numNodes = _; simp [hd1_num, d0, cur])
          (fun v hv => by change d1.len v = d.len v; rw [hd1_len]; simp [d0, cur, Nat.ne_of_lt hv])
          (fun _ => by change d1.len cur = _; rw [hd1_len]; simp [d0, cur, hlen_last])
          (fun v hv => by
            simp only [d2, show v ≠ cur from Nat.ne_of_lt hv, ↓reduceIte]
            rw [hd1_sl]; simp [d0, cur, Nat.ne_of_lt hv])
          (fun _ => by simp [d2, cur])
          (fun v hv => hwf1 v (hd0_wf v (hd1_num ▸ hv)))
          (fun _ => hd1_tr_cur)
          (fun u hu b => by simpa [d2] using hd1_lk_old u hu b)
          (by change d1.numEdges = ∑ v ∈ Finset.range d1.numNodes, (d1.trans v).size
              rw [hd1_sum, hd0_sum, ← hd1_ed])
        obtain ⟨hV', hlong'⟩ := hV2_res
        have hs2_cur : d2.slink2Len cur = d.slinkLen q := by
          have hsl_cur : d2.slink cur = some q := by simp [d2]
          have hsl_q : d2.slink q = d.slink q := by
            simp only [d2, show q ≠ cur from Nat.ne_of_lt hq, ↓reduceIte]
            rw [hd1_sl]; simp [d0, cur, Nat.ne_of_lt hq]
          rw [ConcreteDAWG.slink2Len_some hsl_cur]
          cases hslq : d.slink q with
          | none =>
            rw [ConcreteDAWG.slinkLen_none (hsl_q.trans hslq), ConcreteDAWG.slinkLen_none hslq]
          | some p1 =>
            rw [ConcreteDAWG.slinkLen_some (hsl_q.trans hslq), ConcreteDAWG.slinkLen_some hslq]
            have hp1 := (hV.slink_len_lt hS_ne hq hslq).1
            change d1.len p1 = d.len p1
            rw [hd1_len]; simp [d0, cur, Nat.ne_of_lt hp1]
        have hphi2 : 0 + d2.slink2Len cur ≤ d.slink2Len last + 4 := by
          rw [hs2_cur]
          have h1 := slinkLen_edge_le hS_ne hV hpNode hlk_pq
          have h2 := slinkLen_le_slink2Len_of_iter hS_ne hV hlast hk1_pos (hst_eq ▸ hstop1).symm
          omega
        refine ⟨by rw [hd1_num]; simp [d0, cur],
          by rw [hd1_ed]; simp [d0], _, hV', hlong',
          by rw [hd1_num]; simp [d0, cur], ?_, hphi2, ?_⟩
        · simp only [cur, Nat.lt_irrefl, ↓reduceIte]
          exact (new_class_spec hy_sub hy_suf hy_max hpa_new).2.1.symm
        · rw [hd1_ed, show d0.numEdges = d.numEdges from rfl, Nat.add_sub_cancel_left]
          omega
      · -- **Subcase B2**: secondary edge `(pNode, a, q)`; clone `q`, link `cur`, redirect.
        simp only [hprim, ↓reduceIte]
        have hq_gt : d.len pNode + 1 < d.len q := by omega
        have hsplit : y.length < (dawgLong S y).length := by
          have h1 := hV.len_eq q hq
          rw [show S_prev ++ [p] = S from rfl, ← hy_ep, dawgLongOf_endPos hy_sub] at h1
          dsimp only [y] at h1 hy_len ⊢
          omega
        have hcl_sp := d1.cloneNode_spec q (d.len pNode + 1)
        rcases hcl : d1.cloneNode q (d.len pNode + 1) with ⟨d2, clone, copyCost⟩
        rw [hcl] at hcl_sp; dsimp only at hcl_sp ⊢
        obtain ⟨hcl_eq', hd2_num', hd2_ed, hd2_copy, hd2_len', hd2_sl', hd2_tr'⟩ := hcl_sp
        have hcl_eq : clone = cur + 1 := by rw [hcl_eq', hd1_num]
        have hd2_num : d2.numNodes = clone + 1 := by rw [hd2_num', ← hcl_eq']
        have hd2_len : ∀ x, d2.len x = if x = clone then d.len pNode + 1 else d1.len x := by
          intro x; rw [hd2_len' x, ← hcl_eq']
        have hd2_sl : ∀ x, d2.slink x =
            if x = clone then d1.slink q else if x = q then some clone else d1.slink x := by
          intro x; rw [hd2_sl' x, ← hcl_eq']
        have hd2_tr : ∀ x, d2.trans x = if x = clone then d1.trans q else d1.trans x := by
          intro x; rw [hd2_tr' x, ← hcl_eq']
        set d3 : ConcreteDAWG α := {
          d2 with slink := fun x => if x = cur then some clone else d2.slink x
        }
        have hd3_wf : ∀ x < d3.numNodes, BTree.IsWF 2 (d3.trans x) := by
          intro x hx
          have hx' : x < clone + 1 := by change x < d2.numNodes at hx; omega
          change BTree.IsWF 2 (d2.trans x)
          rw [hd2_tr x]; split_ifs
          · exact hwf1 q (hd0_wf q (by simp [d0, cur]; omega))
          · exact hwf1 x (hd0_wf x (by simp [d0, cur]; omega))
        have hd3_sum : ∑ v ∈ Finset.range d3.numNodes, (d3.trans v).size = d3.numEdges := by
          change ∑ v ∈ Finset.range d2.numNodes, (d2.trans v).size = d2.numEdges
          rw [hd2_num, Finset.sum_range_succ, hd2_tr clone]; simp only [↓reduceIte]
          have hrest : ∑ v ∈ Finset.range clone, (d2.trans v).size =
              ∑ v ∈ Finset.range d1.numNodes, (d1.trans v).size := by
            rw [hcl_eq, show d1.numNodes = cur + 1 by simp [hd1_num, d0]]
            refine Finset.sum_congr rfl fun v hv => ?_
            have hne : v ≠ clone := by have := Finset.mem_range.mp hv; omega
            rw [hd2_tr v]; simp [hne]
          rw [hrest, hd1_sum, hd0_sum, ← hd1_ed, hd2_ed]
        have hd3_agree_p : ∀ x < d.numNodes, d.len x ≤ d.len pNode → d3.trans x = d.trans x := by
          intro x hx hxl
          have hx_nc : x ≠ clone := by omega
          change d2.trans x = d.trans x
          rw [hd2_tr x]; simp only [hx_nc, ↓reduceIte]
          have hnvis : ¬ (∃ j < k1, iterSlink d j (some last) = some x) := by
            rintro ⟨j, hj, hjeq⟩
            have hsp : k1 = j + (k1 - j) := by omega
            have hp_eq : iterSlink d (k1 - j) (some x) = some pNode := by
              have h := (hst_eq ▸ hstop1).symm
              rw [hsp, iterSlink_add, hjeq] at h; exact h
            have hlt_xp := (iterSlink_len_add_le hS_ne hV (k1 - j) x pNode hx hp_eq).2
            omega
          rw [hnvis1 x hnvis]; simp [d0, cur, Nat.ne_of_lt hx]
        have hred := redirectEdgesAux_spec hS_ne hV a q clone hq d.numNodes d3 (some pNode) 0 0
          (by change d.numNodes ≤ d2.numNodes; omega)
          (fun x hx => by
            change d2.len x = d.len x
            rw [hd2_len x]; simp only [show x ≠ clone by omega, ↓reduceIte]
            rw [hd1_len]; simp [d0, cur, Nat.ne_of_lt hx])
          (fun x hx hxq => by
            simp only [d3, show x ≠ cur by omega, ↓reduceIte]
            rw [hd2_sl x]; simp only [show x ≠ clone by omega, hxq, ↓reduceIte]
            rw [hd1_sl]; simp [d0, cur, Nat.ne_of_lt hx])
          hd3_wf (fun u hu => by
            have hueq : u = pNode := Option.some.inj hu.symm; subst u
            exact ⟨hpNode, Nat.lt_of_succ_lt hq_gt, slinkRank_le_numNodes d pNode, hd3_agree_p⟩)
        rcases hrcall : ConcreteDAWG.redirectEdgesAux a q clone d.numNodes d3 (some pNode) 0 0 with
          ⟨d4, redir, rCost⟩
        rw [hrcall] at hred
        dsimp only at hred ⊢
        obtain ⟨_, hd4_num, hd4_len, hd4_sl, hd4_ed, hrCost, hwf4, hvis4, hnvis4, hstop4,
          hsome_j4, hd4_sum⟩ := hred
        simp only [Nat.sub_zero, Nat.zero_add] at hrCost hvis4 hnvis4 hstop4 hsome_j4
        have hvis4_iff := loop3_visited_iff hS_ne hV hpNode hq hlk_pq
          (fun x hx => ⟨(hvis4 x hx).1, (hvis4 x hx).2.1⟩) hstop4
        have hV4_res := validWith_extend_split hV hy_sub hy_suf hy_max hq hy_ep.symm hsplit
          hpNode rfl true (by change true = true ↔ ¬ IsSubstr S (p ++ [a]); simp [hpa_new])
          clone (by simp [hcl_eq, cur])
          (by rw [hd4_num]; exact hd2_num)
          (fun v hv => by
            rw [hd4_len]; change d2.len v = d.len v
            rw [hd2_len v]; simp only [show v ≠ clone by omega, ↓reduceIte]
            rw [hd1_len]; simp [d0, cur, Nat.ne_of_lt hv])
          (fun _ => by
            rw [hd4_len]; change d2.len cur = p.length + 1
            rw [hd2_len cur]; simp only [show cur ≠ clone by omega, ↓reduceIte]
            rw [hd1_len]; simp [d0, cur, hlen_last])
          (by rw [hd4_len]; change d2.len clone = y.length; rw [hd2_len clone]; simp [hy_len])
          (fun v hv hvq => by
            rw [hd4_sl]; simp only [d3, show v ≠ cur by omega, ↓reduceIte]
            rw [hd2_sl v]; simp only [show v ≠ clone by omega, hvq, ↓reduceIte]
            rw [hd1_sl]; simp [d0, cur, Nat.ne_of_lt hv])
          (by rw [hd4_sl]; simp only [d3, show q ≠ cur by omega, ↓reduceIte]
              rw [hd2_sl q]; simp [show q ≠ clone by omega])
          (by rw [hd4_sl]; simp only [d3, show clone ≠ cur by omega, ↓reduceIte]
              rw [hd2_sl clone]; simp only [↓reduceIte]
              rw [hd1_sl]; simp [d0, cur, Nat.ne_of_lt hq])
          (fun _ => by rw [hd4_sl]; simp [d3, cur])
          (fun v hv => hwf4 v (hd3_wf v (hd4_num ▸ hv)))
          (fun _ => by
            have hnc : ¬ (∃ j < redir, iterSlink d j (some pNode) = some cur) := by
              rintro ⟨j, hj, hjeq⟩; have := (hvis4 cur ⟨j, hj, hjeq⟩).1; omega
            rw [hnvis4 cur hnc]; change d2.trans cur = .leaf
            rw [hd2_tr cur]; simp [show cur ≠ clone by omega, hd1_tr_cur])
          (fun b => by
            have hnc : ¬ (∃ j < redir, iterSlink d j (some pNode) = some clone) := by
              rintro ⟨j, hj, hjeq⟩; have := (hvis4 clone ⟨j, hj, hjeq⟩).1; omega
            rw [hnvis4 clone hnc]; change BTree.lookup b (d2.trans clone) = _
            rw [hd2_tr clone]; simp only [↓reduceIte]
            simpa using hd1_lk_old q hq b)
          (fun u hu b => by
            change BTree.lookup b (d4.trans u) =
              if true = true ∧ b = a ∧ endPos S p ⊆ φ u ∧ BTree.lookup a (d.trans u) = none then
                some cur
              else if b = a ∧ φ pNode ⊆ φ u ∧ BTree.lookup a (d.trans u) = some q then
                some clone
              else BTree.lookup b (d.trans u)
            simp only [true_and]
            by_cases hcond1 : b = a ∧ endPos S p ⊆ φ u ∧ BTree.lookup a (d.trans u) = none
            · obtain ⟨rfl, hsub_pu, hnone⟩ := hcond1
              simp only [hsub_pu, hnone, and_self, ↓reduceIte]
              have hnr : ¬ (∃ j < redir, iterSlink d j (some pNode) = some u) := by
                intro hv; have := (hvis4 u hv).2.1; rw [hnone] at this; simp at this
              rw [hnvis4 u hnr]; change BTree.lookup b (d2.trans u) = some cur
              rw [hd2_tr u]; simp only [show u ≠ clone by omega, ↓reduceIte, hd1_lk_old u hu b]
              simp [hsub_pu, hnone]
            · simp only [hcond1, ↓reduceIte]
              by_cases hcond2 : b = a ∧ φ pNode ⊆ φ u ∧ BTree.lookup a (d.trans u) = some q
              · obtain ⟨rfl, hsub_pu, hlk_q⟩ := hcond2
                simp only [hsub_pu, hlk_q, and_self, ↓reduceIte]
                have hv := (hvis4_iff u hu).mpr ⟨hsub_pu, hlk_q⟩
                rw [(hvis4 u hv).2.2, BTree.lookup_insert (hV.trans_wf u hu) b b clone]; simp
              · simp only [hcond2, ↓reduceIte]
                by_cases hvis_u : ∃ j < redir, iterSlink d j (some pNode) = some u
                · have hba : b ≠ a := by
                    intro hba; subst hba
                    exact hcond2 ⟨rfl, (hvis4_iff u hu).mp hvis_u⟩
                  rw [(hvis4 u hvis_u).2.2, BTree.lookup_insert (hV.trans_wf u hu) a b clone]
                  simp [hba]
                · rw [hnvis4 u hvis_u]; change BTree.lookup b (d2.trans u) = _
                  rw [hd2_tr u]; simp only [show u ≠ clone by omega, ↓reduceIte, hd1_lk_old u hu b]
                  simp [hcond1])
          (by rw [hd4_sum, hd3_sum, ← hd4_ed])
        obtain ⟨hV', hlong'⟩ := hV4_res
        have hs2_cur : d4.slink2Len cur = d.slinkLen q := by
          have hsl_cur : d4.slink cur = some clone := by rw [hd4_sl]; simp [d3]
          have hsl_cl : d4.slink clone = d.slink q := by
            rw [hd4_sl]; simp only [d3, show clone ≠ cur by omega, ↓reduceIte]
            rw [hd2_sl clone]; simp only [↓reduceIte]
            rw [hd1_sl]; simp [d0, cur, Nat.ne_of_lt hq]
          rw [ConcreteDAWG.slink2Len_some hsl_cur]
          cases hslq : d.slink q with
          | none =>
            rw [ConcreteDAWG.slinkLen_none (hsl_cl.trans hslq), ConcreteDAWG.slinkLen_none hslq]
          | some p1 =>
            rw [ConcreteDAWG.slinkLen_some (hsl_cl.trans hslq), ConcreteDAWG.slinkLen_some hslq]
            have hp1 := (hV.slink_len_lt hS_ne hq hslq).1
            rw [hd4_len]; change d2.len p1 = d.len p1
            rw [hd2_len p1]; simp only [show p1 ≠ clone by omega, ↓reduceIte]
            rw [hd1_len]; simp [d0, cur, Nat.ne_of_lt hp1]
        have hphi2 : redir + d4.slink2Len cur ≤ d.slink2Len last + 4 := by
          rw [hs2_cur]
          by_cases hr1 : redir ≤ 1
          · have h1 := slinkLen_edge_le hS_ne hV hpNode hlk_pq
            have h2 := slinkLen_le_slink2Len_of_iter hS_ne hV hlast hk1_pos (hst_eq ▸ hstop1).symm
            omega
          · obtain ⟨uLast, hul⟩ := hsome_j4 (redir - 1) (by omega)
            have huLast_vis : ∃ j < redir, iterSlink d j (some pNode) = some uLast :=
              ⟨redir - 1, by omega, hul⟩
            obtain ⟨huLast, hlk_uL, _⟩ := hvis4 uLast huLast_vis
            have hcomb : iterSlink d (k1 + (redir - 1)) (some last) = some uLast := by
              rw [iterSlink_add, ← hstop1, hst_eq]; exact hul
            have h1 := len_add_le_slink2Len hS_ne hV hlast (by omega) hcomb
            have h2 := slinkLen_edge_le hS_ne hV huLast hlk_uL
            have h3 := slinkLen_le_len hS_ne hV huLast
            omega
        refine ⟨by rw [hd4_num]; change d.numNodes ≤ d2.numNodes; omega,
          by rw [hd4_ed]; change d.numEdges ≤ d2.numEdges
             rw [hd2_ed, hd1_ed]; simp only [d0]; omega,
          _, hV', hlong', by rw [hd4_num]; change cur < d2.numNodes; omega, ?_, hphi2, ?_⟩
        · have hne_c : cur ≠ clone := by omega
          simp only [cur, Nat.lt_irrefl, hne_c, ↓reduceIte]
          exact (new_class_spec hy_sub hy_suf hy_max hpa_new).2.1.symm
        · rw [hd4_ed]; dsimp only [d3]
          change rCost ≤ redir * (8 * L + 2) + (4 * L + 1) at hrCost
          change copyCost = (d1.trans q).size * (4 * L + 1) + 1 at hd2_copy
          rw [hd2_ed, hd1_ed, show d0.numEdges = d.numEdges from rfl,
            show d.numEdges + k1 + (d1.trans q).size - d.numEdges = k1 + (d1.trans q).size by omega,
            hd2_copy, Nat.add_mul]
          have hmul : (d1.trans q).size * (4 * L + 1) ≤ (d1.trans q).size * (8 * L + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          omega

/-- Nonnegative edge-slack potential `Φ_DAWG(S, d) = (8 * (Nat.log 2 σ + 1) + 2) * (3 n - |E|)`
amortizing Blumer et al.'s (1987) online multi-string DAWG update (`main.tex:548–554`). -/
def dawgPotential (S : List (List α)) (d : ConcreteDAWG α) : ℕ :=
  (8 * (Nat.log 2 (Fintype.card α) + 1) + 2) * (3 * totalLen S - d.numEdges)

omit [LinearOrder α] in
/-- Potential is identically `0` on the initial empty DAWG `ConcreteDAWG.init`. -/
theorem dawgPotential_init :
    dawgPotential ([] : List (List α)) (ConcreteDAWG.init : ConcreteDAWG α) = 0 := by
  simp [dawgPotential, totalLen_nil]

/-- Helper induction for `insertCharsAux` accumulating `extendChar_spec` left-to-right over
`rest : List α` from prefix `p`. -/
private theorem insertCharsAux_spec {S_prev : List (List α)} :
    ∀ (rest p : List α) (d : ConcreteDAWG α) (φ : ℕ → Finset (ℕ × ℕ)) (last cost0 : ℕ),
      d.ValidWith (S_prev ++ [p]) φ →
      last < d.numNodes →
      φ last = endPos (S_prev ++ [p]) p →
      let (d', endNode, cost') := d.insertCharsAux last rest cost0
      let L := Nat.log 2 (Fintype.card α) + 1
      d.numNodes ≤ d'.numNodes ∧
      d.numEdges ≤ d'.numEdges ∧
      ∃ φ',
        d'.ValidWith (S_prev ++ [p ++ rest]) φ' ∧
        (∀ v < d.numNodes, dawgLongOf (S_prev ++ [p ++ rest]) (φ' v) =
          dawgLongOf (S_prev ++ [p]) (φ v)) ∧
        endNode < d'.numNodes ∧
        φ' endNode = endPos (S_prev ++ [p ++ rest]) (p ++ rest) ∧
        cost' + d'.slink2Len endNode * (8 * L + 2) ≤
          cost0 + d.slink2Len last * (8 * L + 2) +
          (d'.numEdges - d.numEdges) * (8 * L + 2) + rest.length * (48 * L + 17) := by
  intro rest
  induction rest with
  | nil =>
    intro p d φ last cost0 hV hlast hφlast
    simp only [ConcreteDAWG.insertCharsAux_nil, List.append_nil, List.length_nil, Nat.zero_mul,
      Nat.add_zero, Nat.sub_self]
    exact ⟨le_rfl, le_rfl, φ, hV, fun _ _ => rfl, hlast, hφlast, le_rfl⟩
  | cons a rest ih =>
    intro p d φ last cost0 hV hlast hφlast
    have hstep := ConcreteDAWG.extendChar_spec a hV hlast hφlast
    rcases hext : d.extendChar last a with ⟨d1, last1, redir, stepCost⟩
    rw [hext] at hstep
    dsimp only at hstep
    obtain ⟨hN1, hE1, φ1, hV1, hlong1, hlast1, hφlast1, hphi2, hsc⟩ := hstep
    have hrec := ih (p ++ [a]) d1 φ1 last1 (cost0 + stepCost) hV1 hlast1 hφlast1
    simp only [ConcreteDAWG.insertCharsAux_cons, hext]
    rcases hcall : d1.insertCharsAux last1 rest (cost0 + stepCost) with ⟨d', endNode, cost'⟩
    rw [hcall] at hrec
    dsimp only at hrec ⊢
    obtain ⟨hN2, hE2, φ', hV', hlong2, hend, hφend, hcost_rec⟩ := hrec
    have happ : p ++ a :: rest = (p ++ [a]) ++ rest := by simp
    rw [happ]
    refine ⟨le_trans hN1 hN2, le_trans hE1 hE2, φ', hV', ?_, hend, hφend, ?_⟩
    · intro v hv
      rw [hlong2 v (lt_of_lt_of_le hv hN1), hlong1 v hv]
    · set L := Nat.log 2 (Fintype.card α) + 1
      have hsub_ed : d'.numEdges - d.numEdges =
          (d'.numEdges - d1.numEdges) + (d1.numEdges - d.numEdges) := by omega
      have hlen_c : (a :: rest).length = rest.length + 1 := rfl
      rw [hsub_ed, hlen_c]
      nlinarith

/-- Exact full-string online DAWG update invariant (`ConcreteDAWG.insertString_spec`):
inserting `s` into a valid `ConcreteDAWG` for `S` produces a valid `ConcreteDAWG` for `S ++ [s]`
with `dawgLongOf` preserved on all old vertices `v < d.numNodes`, `endNode` representing
`endPos (S ++ [s]) s`, `O(‖S ++ [s]‖)` space (`≤ 12 * totalLen (S ++ [s]) + 3`), and exact
amortized complexity `≤ (72 * (Nat.log 2 σ + 1) + 23) * |s| + 1`. -/
theorem ConcreteDAWG.insertString_spec {S : List (List α)} {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hV : d.ValidWith S φ) (s : List α) :
    let (d', endNode, cost) := d.insertString s
    let L := Nat.log 2 (Fintype.card α) + 1
    d.numNodes ≤ d'.numNodes ∧
    d.numEdges ≤ d'.numEdges ∧
    ∃ φ',
      d'.ValidWith (S ++ [s]) φ' ∧
      (∀ v < d.numNodes, dawgLongOf (S ++ [s]) (φ' v) = dawgLongOf S (φ v)) ∧
      endNode < d'.numNodes ∧
      φ' endNode = endPos (S ++ [s]) s ∧
      d'.space ≤ 12 * totalLen (S ++ [s]) + 3 ∧
      cost + dawgPotential (S ++ [s]) d' ≤
        dawgPotential S d + (72 * L + 23) * s.length + 1 := by
  obtain ⟨hV0, hlong0⟩ := hV.liftNil
  have hrec := insertCharsAux_spec (S_prev := S) s [] d _ 0 0 hV0 hV0.numNodes_pos hV0.root_eq
  rw [ConcreteDAWG.insertString_eq_insertCharsAux]
  rcases hcall : d.insertCharsAux 0 s 0 with ⟨d', endNode, cost⟩
  rw [hcall] at hrec
  dsimp only [List.nil_append] at hrec ⊢
  obtain ⟨hN, hE, φ', hV', hlong', hend, hφend, hcost⟩ := hrec
  have hs2_0 : d.slink2Len 0 = 0 := ConcreteDAWG.slink2Len_none hV.slink_root
  have htl : totalLen (S ++ [s]) = totalLen S + s.length := by
    rw [totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
  have hed_d : d.numEdges ≤ 3 * totalLen S := hV.numEdges_eq ▸ card_dawgEdges_le
  have hed_d' : d'.numEdges ≤ 3 * totalLen (S ++ [s]) := hV'.numEdges_eq ▸ card_dawgEdges_le
  refine ⟨hN, hE, φ', hV', fun v hv => (hlong' v hv).trans (hlong0 v hv), hend, hφend,
    hV'.space_le, ?_⟩
  unfold dawgPotential
  set L := Nat.log 2 (Fintype.card α) + 1
  have hbal : (d'.numEdges - d.numEdges) + (3 * totalLen (S ++ [s]) - d'.numEdges) =
      (3 * totalLen S - d.numEdges) + 3 * s.length := by omega
  rw [hs2_0] at hcost
  nlinarith

/-- **Theorem 2 (`theo:DAWG_update`, Blumer et al. 1987, `main.tex:548–554`)**:
Given a valid `O(‖𝒮‖)`-space `ConcreteDAWG` for `𝒮` over an ordered alphabet of size `σ` and a
new string `s`, `ConcreteDAWG.insertString` updates it to a valid `O(‖𝒮 ++ [s]‖)`-space
`ConcreteDAWG` for `𝒮 ++ [s]` in **amortized** `O(|s| (log σ + 1))` elementary operations
(`≤ (72 * (Nat.log 2 σ + 1) + 23) * |s| + 1` with nonnegative edge-slack potential
`dawgPotential`, which starts at `0` on `ConcreteDAWG.init`). -/
theorem theo_DAWG_update {S : List (List α)} {d : ConcreteDAWG α} (hV : d.Valid S) (s : List α) :
    let (d', _endNode, cost) := d.insertString s
    let L := Nat.log 2 (Fintype.card α) + 1
    d'.Valid (S ++ [s]) ∧
    d'.space ≤ 12 * totalLen (S ++ [s]) + 3 ∧
    cost + dawgPotential (S ++ [s]) d' ≤ dawgPotential S d + (72 * L + 23) * s.length + 1 := by
  rcases hV with ⟨φ, hφ⟩
  have h := ConcreteDAWG.insertString_spec hφ s
  rcases hcall : d.insertString s with ⟨d', endNode, cost⟩
  rw [hcall] at h
  dsimp only at h ⊢
  obtain ⟨_, _, φ', hV', _, _, _, hspace, hamort⟩ := h
  exact ⟨⟨φ', hV'⟩, hspace, hamort⟩

end AmortizedUpdate

end Papers.arxiv_2407_17814
