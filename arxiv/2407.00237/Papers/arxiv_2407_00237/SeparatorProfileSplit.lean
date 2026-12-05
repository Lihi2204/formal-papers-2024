module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/



public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_2407_00237.SeparatorProfileDefs
public import Papers.arxiv_2407_00237.SeparatorProfileSound

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1c): Bag Encoding, Separator Lemma, Dipath Splitting, and Fold Completeness

Core completeness infrastructure for the separator-profile dynamic program: encoding bags of
cardinality `≤ w + 1` as codes `< n ^ (w + 1)`, the tree-decomposition child-separator lemma,
minimal separator dipath splitting, connected-component localization, and `fold_mergeMasks` /
`followStep` / `acceptStep` completeness.

## Main results

* `Papers.arxiv_2407_00237.exists_code_sepFinset_eq`
* `Papers.arxiv_2407_00237.exists_child_bag_of_comp`
* `Papers.arxiv_2407_00237.split_dipath_at_finset`
* `Papers.arxiv_2407_00237.fold_mergeMasks_complete`
-/

public section

namespace Papers.arxiv_2407_00237

section SeparatorProfileSplit

/-! ### 1. Encoding width-`≤ w` bags as separator codes `< n ^ (w + 1)` -/

/-- Pack `w + 1` base-`n` digits `f 0, ..., f w` into a code `< n ^ (w + 1)`. -/
private def packCode (n w : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range (w + 1)).foldl (fun acc k ↦ acc + f k * n ^ k) 0

private theorem packCode_aux (B : ℕ) (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i, f i < B) :
    ∀ m,
      (List.range m).foldl (fun a i ↦ a + f i * B ^ i) 0 < B ^ m ∧
      ∀ i < m, ((List.range m).foldl (fun a i ↦ a + f i * B ^ i) 0 / B ^ i) % B = f i := by
  intro m
  induction m with
  | zero => exact ⟨by simp, fun _ h ↦ by omega⟩
  | succ m ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range m).foldl (fun a i ↦ a + f i * B ^ i) 0
    obtain ⟨hacc_lt, hacc_dig⟩ := ih
    have hfm : f m < B := hf m
    have hlt : acc + f m * B ^ m < B ^ (m + 1) := by
      have h1 : acc + f m * B ^ m < B ^ m + f m * B ^ m := Nat.add_lt_add_right hacc_lt _
      have h2 : B ^ m + f m * B ^ m = (f m + 1) * B ^ m := by ring
      have h3 : (f m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right _ hfm
      have h4 : B * B ^ m = B ^ (m + 1) := by rw [pow_succ']
      omega
    refine ⟨hlt, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
    · have hpow : B ^ m = B ^ i * B ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hpos : 0 < B ^ i := pow_pos hB i
      have hdiv : (acc + f m * B ^ m) / B ^ i = acc / B ^ i + f m * B ^ (m - i) := by
        rw [hpow, show f m * (B ^ i * B ^ (m - i)) = (f m * B ^ (m - i)) * B ^ i by ring,
          Nat.add_mul_div_right _ _ hpos]
      rw [hdiv]
      have hdvd : B ∣ f m * B ^ (m - i) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - i ≠ 0)
        rw [hd, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left B _) _
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Nat.add_mul_mod_self_left, hacc_dig i hlt']
    · have hpos : 0 < B ^ i := pow_pos hB i
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hacc_lt, Nat.zero_add,
        Nat.mod_eq_of_lt hfm]

/-- Every finset `B ⊆ Fin n` of size `≤ w + 1` admits a code `< n ^ (w + 1)` whose augmented
separator equals `B ∪ {v₁, v₂, v₃, v₄}`. -/
theorem exists_code_sepFinset_eq {w n v₁ v₂ v₃ v₄ : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    (B : Finset (Fin n)) (hcard : B.card ≤ w + 1) :
    ∃ code < n ^ (w + 1),
      sepFinset w n v₁ v₂ v₃ v₄ code =
        B ∪ {⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩, ⟨v₄, hv₄⟩} := by
  have hn : 0 < n := by omega
  let L := B.toList
  have hLlen : L.length ≤ w + 1 := by simpa [L] using hcard
  let f : ℕ → ℕ := fun k ↦ if h : k < L.length then (L[k]).val else v₁
  have hf : ∀ k, f k < n := fun k ↦ by
    dsimp only [f]; split_ifs with h
    · exact (L[k]).isLt
    · exact hv₁
  obtain ⟨hcode_lt, hcode_dig⟩ := packCode_aux n hn f hf (w + 1)
  refine ⟨packCode n w f, hcode_lt, ?_⟩
  ext u
  simp only [mem_sepFinset_iff, inSep_eq_true_iff,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, hval⟩
    rcases i with _ | _ | _ | _ | k
    · right; left; exact Fin.ext hval.symm
    · right; right; left; exact Fin.ext hval.symm
    · right; right; right; left; exact Fin.ext hval.symm
    · right; right; right; right; exact Fin.ext hval.symm
    · have hk : k < w + 1 := by omega
      have hsv : slotVal n v₁ v₂ v₃ v₄ (packCode n w f) (k + 4) = f k := by
        simpa [slotVal_add_four, packCode] using hcode_dig k hk
      rw [hsv] at hval
      dsimp only [f] at hval
      split_ifs at hval with hkl
      · left
        have hmem : L[k] ∈ B := Finset.mem_toList.mp (List.getElem_mem hkl)
        have heq : u = L[k] := Fin.ext hval.symm
        exact heq ▸ hmem
      · right; left; exact Fin.ext hval.symm
  · rintro (huB | rfl | rfl | rfl | rfl)
    · have huL : u ∈ L := Finset.mem_toList.mpr huB
      obtain ⟨k, hkl, hLk⟩ := List.mem_iff_getElem.mp huL
      refine ⟨k + 4, by omega, ?_⟩
      have hsv : slotVal n v₁ v₂ v₃ v₄ (packCode n w f) (k + 4) = f k := by
        simpa [slotVal_add_four, packCode] using hcode_dig k (by omega)
      rw [hsv]; simp [f, hkl, hLk]
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩

/-! ### 2. Tree-decomposition separator lemma -/

/-- Find the first vertex in `F` along a simple path `p` in `T` starting outside `F` and ending
inside `F`, carrying `p₀.support ⊆ p.support`. -/
private theorem exists_first_in_set_on_path' {I : Type*} {T : SimpleGraph I} {F : Set I}
    {a b : I} (p : T.Walk a b) (hp : p.IsPath) (ha : a ∉ F) (hb : b ∈ F) :
    ∃ (t₁ : I) (p₀ : T.Walk a t₁),
      t₁ ∈ F ∧ p₀.IsPath ∧ (∀ z ∈ p₀.support, z ∈ p.support) ∧
      ∀ z ∈ p₀.support, z ≠ t₁ → z ∉ F := by
  induction p with
  | nil => exact absurd hb ha
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ F
    · refine ⟨y, SimpleGraph.Walk.cons hxy .nil, hy,
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hxy.ne]),
        fun w hw ↦ ?_, fun w hw hne ↦ ?_⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw ⊢
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (SimpleGraph.Walk.start_mem_support q)
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ha
        · exact absurd rfl hne
    · obtain ⟨t₁, q₀, ht₁, hq₀, hsub, hav⟩ := ih hp.of_cons hy hb
      have hx_not_q : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hx_not_q₀ : x ∉ q₀.support := fun h ↦ hx_not_q (hsub x h)
      refine ⟨t₁, SimpleGraph.Walk.cons hxy q₀, ht₁, hq₀.cons hx_not_q₀, fun w hw ↦ ?_,
        fun w hw hne ↦ ?_⟩
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw'
        · exact Or.inl rfl
        · exact Or.inr (hsub w hw')
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact ha
        · exact hav w hw' hne

/-- Tree-decomposition separator lemma: given a tree decomposition `(T, X)` of
`underlyingGraph (digraphOfBits n adj)` with bag codes `bagCode : Fin m → ℕ`, for any bag `t₀`
and any connected component `C` of `H \ sepFinset (bagCode t₀)` with representative `r ∈ C`, there
exists a bag `t₁ : Fin m` satisfying `validChildSep ... (bagCode t₀) r (bagCode t₁) = true`. -/
theorem exists_child_bag_of_comp {w n m : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    {T : SimpleGraph (Fin m)} {X : Fin m → Set (Fin n)}
    (hTD : (underlyingGraph (digraphOfBits n adj)).IsTreeDecomposition T X)
    (bagCode : Fin m → ℕ)
    (hbag_eq : ∀ (t : Fin m) (u : Fin n),
      u ∈ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t) ↔
        u ∈ X t ∨ u ∈ ({⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩, ⟨v₄, hv₄⟩} : Finset (Fin n)))
    (t₀ : Fin m) (r : Fin n) (hr : r ∉ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₀)) :
    ∃ t₁ : Fin m,
      validChildSep w n adj v₁ v₂ v₃ v₄ (bagCode t₀) r.val (bagCode t₁) = true := by
  classical
  let H := underlyingGraph (digraphOfBits n adj)
  let C := compFinset w n adj v₁ v₂ v₃ v₄ (bagCode t₀) r.val
  have hrC : r ∈ C := mem_compFinset_self hr
  -- `H.induce (C : Set (Fin n))` is connected.
  have hC_conn : (H.induce (C : Set (Fin n))).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨r, hrC⟩⟩⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [C, Finset.mem_coe, mem_compFinset_iff] at hx hy
    obtain ⟨px, hpx⟩ := (compMask_getD_eq_true_iff (r := r) (u := x)).mp hx
    obtain ⟨py, hpy⟩ := (compMask_getD_eq_true_iff (r := r) (u := y)).mp hy
    have hpx_inC : ∀ z ∈ px.support, z ∈ (C : Set (Fin n)) := by
      intro z hz
      let hsub := SimpleGraph.Walk.takeUntil px z hz
      have hsub_av : ∀ a ∈ hsub.support, a ∉ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₀) := fun a ha ↦
        hpx a (SimpleGraph.Walk.support_takeUntil_subset_support px hz ha)
      simpa [C, mem_compFinset_iff] using
        (compMask_getD_eq_true_iff (r := r) (u := z)).mpr ⟨hsub, hsub_av⟩
    have hpy_inC : ∀ z ∈ py.support, z ∈ (C : Set (Fin n)) := by
      intro z hz
      let hsub := SimpleGraph.Walk.takeUntil py z hz
      have hsub_av : ∀ a ∈ hsub.support, a ∉ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₀) := fun a ha ↦
        hpy a (SimpleGraph.Walk.support_takeUntil_subset_support py hz ha)
      simpa [C, mem_compFinset_iff] using
        (compMask_getD_eq_true_iff (r := r) (u := z)).mpr ⟨hsub, hsub_av⟩
    let p : H.Walk x y := px.reverse.append py
    have hp_inC : ∀ z ∈ p.support, z ∈ (C : Set (Fin n)) := by
      intro z hz
      rcases (SimpleGraph.Walk.mem_support_append_iff px.reverse py).mp hz with h1 | h2
      · exact hpx_inC z (by simpa using h1)
      · exact hpy_inC z h2
    exact ⟨p.induce (C : Set (Fin n)) hp_inC⟩
  let F := SimpleGraph.bagFiber X (C : Set (Fin n))
  have hF_conn : (T.induce F).Connected := hTD.connected_bagFiber hC_conn
  have ht0_notF : t₀ ∉ F := by
    rintro ⟨z, hzX, hzC⟩
    have hzS : z ∈ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₀) := (hbag_eq t₀ z).mpr (Or.inl hzX)
    exact Finset.disjoint_left.mp
      (compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ (bagCode t₀) r.val) hzC hzS
  obtain ⟨⟨tStar, htStar⟩⟩ := hF_conn.nonempty
  obtain ⟨p, hp, _⟩ := hTD.isTree.existsUnique_path t₀ tStar
  obtain ⟨t₁, p₀, ht₁, hp₀, _, hp₀_av⟩ := exists_first_in_set_on_path' p hp ht0_notF htStar
  refine ⟨t₁, ?_⟩
  rw [validChildSep_eq_true_iff]
  refine ⟨fun u hun ↦ ?_, ?_⟩
  · let uF : Fin n := ⟨u, hun⟩
    by_cases huS : inSep w n v₁ v₂ v₃ v₄ (bagCode t₀) u = true
    · by_cases hnbr : ∃ c < n,
          (compMask w n adj v₁ v₂ v₃ v₄ (bagCode t₀) r.val).getD c false = true ∧
          uAdjBits n adj u c = true
      · right; right
        obtain ⟨c, hcn, hcC, huc⟩ := hnbr
        have hc_memC : (⟨c, hcn⟩ : Fin n) ∈ C := mem_compFinset_iff.mpr hcC
        have hu_memS0 : uF ∈ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₀) := mem_sepFinset_iff.mpr huS
        have hu_memS1 : uF ∈ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₁) := by
          rw [hbag_eq t₁]
          rcases (hbag_eq t₀ uF).mp hu_memS0 with huX0' | huTerm
          · left
            have hadj : H.Adj uF ⟨c, hcn⟩ := uAdjBits_eq_true_iff.mp huc
            obtain ⟨t_e, hte_u, hte_c⟩ := hTD.exists_bag_of_adj hadj
            have hte_F : t_e ∈ F := ⟨⟨c, hcn⟩, hte_c, hc_memC⟩
            obtain ⟨q_ind⟩ := hF_conn.preconnected ⟨t₁, ht₁⟩ ⟨t_e, hte_F⟩
            let ι : T.induce F →g T := { toFun := Subtype.val, map_rel' := fun h ↦ h }
            let q : T.Walk t₁ t_e := q_ind.toPath.val.map ι
            have hq_path : q.IsPath := q_ind.toPath.property.map Subtype.coe_injective
            have hq_inF : ∀ z ∈ q.support, z ∈ F := by
              intro z hz
              rw [SimpleGraph.Walk.support_map] at hz
              rcases List.mem_map.mp hz with ⟨a, _, rfl⟩
              exact a.2
            have hpq_path : (p₀.append q).IsPath := by
              rw [SimpleGraph.Walk.isPath_def,
                SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append]
              refine ⟨hp₀.support_nodup.sublist (List.dropLast_sublist _), hq_path.support_nodup,
                fun a ha b hb hab ↦ ?_⟩
              subst hab
              have ha_mem : a ∈ p₀.support := (List.dropLast_sublist _).subset ha
              have ha_ne : a ≠ t₁ := by
                intro heq; subst a
                have hdl := SimpleGraph.Walk.dropLast_support_concat p₀
                have hnd := hp₀.support_nodup
                rw [← hdl, List.nodup_append] at hnd
                exact hnd.2.2 t₁ ha t₁ (by simp) rfl
              exact hp₀_av a ha_mem ha_ne (hq_inF a hb)
            have ht1_mem : t₁ ∈ (p₀.append q).support :=
              (SimpleGraph.Walk.mem_support_append_iff p₀ q).mpr
                (Or.inl (SimpleGraph.Walk.end_mem_support p₀))
            exact (SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset
              hTD.isTree).mp (hTD.preconnected_fiber uF) huX0' hte_u hpq_path ht1_mem
          · exact Or.inr huTerm
        exact mem_sepFinset_iff.mp hu_memS1
      · right; left
        intro c hc hcm
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        exact hnbr ⟨c, hc, hcm, htrue⟩
    · left; exact Bool.eq_false_iff.mpr huS
  · obtain ⟨c, hcX1, hcC⟩ := ht₁
    refine ⟨c.val, c.isLt, mem_compFinset_iff.mp hcC, ?_⟩
    have hcS1 : c ∈ sepFinset w n v₁ v₂ v₃ v₄ (bagCode t₁) := (hbag_eq t₁ c).mpr (Or.inl hcX1)
    exact mem_sepFinset_iff.mp hcS1

/-! ### 3. Splitting a simple dipath at a separator finset `S` -/

/-- Auxiliary lemma: split a nonempty list `l` containing a vertex of `S` at its first element in
`S`. -/
private theorem split_list_at_first_mem {α : Type*} (S : Finset α) :
    ∀ (l : List α), (∃ x ∈ l, x ∈ S) →
      ∃ (mid : List α) (m : α) (suf : List α),
        l = mid ++ m :: suf ∧ m ∈ S ∧ ∀ z ∈ mid, z ∉ S := by
  classical
  intro l
  induction l with
  | nil => rintro ⟨x, hx, _⟩; cases hx
  | cons a l ih =>
    intro hex
    by_cases ha : a ∈ S
    · exact ⟨[], a, l, rfl, ha, fun _ h ↦ by cases h⟩
    · have hex' : ∃ x ∈ l, x ∈ S := by
        obtain ⟨x, hx, hxS⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact absurd hxS ha
        · exact ⟨x, hxl, hxS⟩
      obtain ⟨mid, m, suf, heq, hm, hav⟩ := ih hex'
      refine ⟨a :: mid, m, suf, by simp [heq], hm, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha
      · exact hav z hz'

/-- Every contiguous sublist of a simple dipath starting at `a` and ending at `b` is a simple
dipath from `a` to `b`. -/
private theorem isDipath_of_split {α : Type*} {G : Digraph α} {s t m : α}
    {P pre suf : List α} (hP : G.IsDipath s t P) (hEq : P = pre ++ m :: suf) :
    G.IsDipath s m (pre ++ [m]) ∧ G.IsDipath m t (m :: suf) ∧
    pathParity P = pathParity (pre ++ [m]) + pathParity (m :: suf) := by
  obtain ⟨hnd, hhead, hlast, hchain⟩ := hP
  rw [hEq] at hnd hhead hlast hchain
  have hchain_left : (pre ++ [m]).IsChain G.Adj := by
    have hsplit : pre ++ m :: suf = (pre ++ [m]) ++ suf := by simp [List.append_assoc]
    rw [hsplit] at hchain
    exact hchain.left_of_append
  have hchain_right : (m :: suf).IsChain G.Adj := hchain.right_of_append
  have hnd_left : (pre ++ [m]).Nodup := by
    have hsplit : pre ++ m :: suf = (pre ++ [m]) ++ suf := by simp [List.append_assoc]
    rw [hsplit] at hnd
    exact hnd.of_append_left
  have hnd_right : (m :: suf).Nodup := hnd.of_append_right
  have hhead_left : (pre ++ [m]).head? = some s := by
    cases pre with
    | nil => simpa using hhead
    | cons a l => simpa using hhead
  have hlast_left : (pre ++ [m]).getLast? = some m := by simp
  have hlast_right : (m :: suf).getLast? = some t := by
    simpa [List.getLast?_append_of_ne_nil] using hlast
  have hdipL : G.IsDipath s m (pre ++ [m]) := ⟨hnd_left, hhead_left, hlast_left, hchain_left⟩
  have hdipR : G.IsDipath m t (m :: suf) := ⟨hnd_right, rfl, hlast_right, hchain_right⟩
  have hpar : pathParity P = pathParity (pre ++ [m]) + pathParity (m :: suf) := by
    have hcat := (isDipath_append_of_inter_eq hdipL hdipR (fun x hxL hxR ↦ by
      have hsplit : pre ++ m :: suf = pre ++ [m] ++ suf := by simp [List.append_assoc]
      rcases List.mem_cons.mp hxR with rfl | hxsuf
      · rfl
      · exfalso
        rw [hsplit, List.nodup_append] at hnd
        exact hnd.2.2 x hxL x hxsuf rfl)).2
    have heq' : (pre ++ [m]) ++ (m :: suf).tail = P := by
      rw [hEq]; simp [List.append_assoc]
    rw [← heq', hcat]
  exact ⟨hdipL, hdipR, hpar⟩

/-- Split any simple dipath `P` between distinct vertices `s, t ∈ S` into minimal `S`-to-`S`
segments `R 0, ..., R (k - 1)` connecting distinct vertices `u 0 = s, ..., u k = t` in `S`. -/
theorem split_dipath_at_finset {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {s t : Fin n} {P : List (Fin n)} (hP : G.IsDipath s t P)
    (hs : s ∈ S) (ht : t ∈ S) (hne : s ≠ t) :
    ∃ (k : ℕ) (u : ℕ → Fin n) (R : ℕ → List (Fin n)),
      1 ≤ k ∧
      u 0 = s ∧ u k = t ∧
      (∀ i ≤ k, u i ∈ S) ∧
      (∀ i j, i ≤ k → j ≤ k → u i = u j → i = j) ∧
      (∀ i < k, G.IsDipath (u i) (u (i + 1)) (R i) ∧
        ∀ x ∈ R i, x ≠ u i → x ≠ u (i + 1) → x ∉ S) ∧
      (∀ i < k, ∀ x ∈ R i, x ∈ P) ∧
      (∀ x ∈ P, x ∈ S → ∃ i ≤ k, x = u i) ∧
      (∀ x ∈ P, x ∉ S → ∃ i < k, x ∈ R i) ∧
      (∀ i₁ i₂, i₁ < k → i₂ < k → i₁ ≠ i₂ →
        ∀ x, x ∉ S → x ∈ R i₁ → x ∈ R i₂ → False) ∧
      (∀ a b, a ∈ P → b ∈ P → a ∈ S → b ∈ S →
        (∃ pre mid suf, P = pre ++ a :: mid ++ b :: suf) →
        ∃ i j, i < j ∧ j ≤ k ∧ u i = a ∧ u j = b) ∧
      (pathParity P = (List.range k).foldl (fun acc i ↦ acc + pathParity (R i)) (0 : ZMod 2)) := by
  have haux : ∀ L (s t : Fin n) (P : List (Fin n)), P.length ≤ L →
      G.IsDipath s t P → s ∈ S → t ∈ S → s ≠ t →
      ∃ (k : ℕ) (u : ℕ → Fin n) (R : ℕ → List (Fin n)),
        1 ≤ k ∧
        u 0 = s ∧ u k = t ∧
        (∀ i ≤ k, u i ∈ S) ∧
        (∀ i j, i ≤ k → j ≤ k → u i = u j → i = j) ∧
        (∀ i < k, G.IsDipath (u i) (u (i + 1)) (R i) ∧
          ∀ x ∈ R i, x ≠ u i → x ≠ u (i + 1) → x ∉ S) ∧
        (∀ i < k, ∀ x ∈ R i, x ∈ P) ∧
        (∀ x ∈ P, x ∈ S → ∃ i ≤ k, x = u i) ∧
        (∀ x ∈ P, x ∉ S → ∃ i < k, x ∈ R i) ∧
        (∀ i₁ i₂, i₁ < k → i₂ < k → i₁ ≠ i₂ →
          ∀ x, x ∉ S → x ∈ R i₁ → x ∈ R i₂ → False) ∧
        (∀ a b, a ∈ P → b ∈ P → a ∈ S → b ∈ S →
          (∃ pre mid suf, P = pre ++ a :: mid ++ b :: suf) →
          ∃ i j, i < j ∧ j ≤ k ∧ u i = a ∧ u j = b) ∧
        (pathParity P =
          (List.range k).foldl (fun acc i ↦ acc + pathParity (R i)) (0 : ZMod 2)) := by
    intro L
    induction L with
    | zero =>
      intro s t P hlen hP _ _ _
      have := isDipath_ne_nil hP
      cases P with
      | nil => exact absurd rfl this
      | cons _ _ => simp at hlen
    | succ L ih =>
      intro s t P hlen hP hs ht hne
      obtain ⟨a, rest, hPc⟩ := List.exists_cons_of_ne_nil (isDipath_ne_nil hP)
      have has : a = s := Option.some.inj (by simpa [hPc] using hP.2.1)
      subst a
      have ht_rest : t ∈ rest := by
        have htP := isDipath_end_mem hP
        rw [hPc] at htP
        rcases List.mem_cons.mp htP with rfl | htr
        · exact absurd rfl hne
        · exact htr
      obtain ⟨mid, m, suf, hrest, hmS, hmid_av⟩ := split_list_at_first_mem S rest ⟨t, ht_rest, ht⟩
      have hPsplit : P = (s :: mid) ++ m :: suf := by rw [hPc, hrest]; rfl
      obtain ⟨hR0, hP', hpar_split⟩ := isDipath_of_split hP hPsplit
      have hR0_int : ∀ x ∈ (s :: mid) ++ [m], x ≠ s → x ≠ m → x ∉ S := by
        intro x hx hxs hxm
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | hxmid | rfl
        · exact absurd rfl hxs
        · exact hmid_av x hxmid
        · exact absurd rfl hxm
      by_cases hmt : m = t
      · subst m
        have hsuf_nil : suf = [] := by
          cases suf with
          | nil => rfl
          | cons b bs =>
            exfalso
            have hlast := hP'.2.2.1
            have htm : t ∈ b :: bs :=
              List.mem_of_getLast? (by simpa using hlast : (b :: bs).getLast? = some t)
            exact (List.nodup_cons.mp hP'.1).1 htm
        have hP_eq : P = (s :: mid) ++ [t] := by rw [hPsplit, hsuf_nil]
        refine ⟨1, fun i ↦ if i = 0 then s else t, fun _ ↦ P, le_rfl, rfl, rfl,
          fun i _ ↦ by dsimp only; split_ifs <;> assumption,
          fun i j hi hj heq ↦ by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
            · rfl
            · exact absurd heq hne
            · exact absurd heq.symm hne
            · rfl,
          fun i hi ↦ by
            have hi0 : i = 0 := by omega
            subst hi0
            exact ⟨hP, fun x hx hxs hxm ↦ hR0_int x (hP_eq ▸ hx) hxs hxm⟩,
          fun _ _ _ hx ↦ hx,
          fun x hx hxS ↦ by
            rw [hP_eq] at hx
            simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
              or_false] at hx
            rcases hx with rfl | hxmid | rfl
            · exact ⟨0, by omega, rfl⟩
            · exact absurd hxS (hmid_av x hxmid)
            · exact ⟨1, le_rfl, rfl⟩,
          fun x hx _ ↦ ⟨0, Nat.zero_lt_one, hx⟩,
          fun i₁ i₂ h1 h2 hne' ↦ by omega,
          fun a b ha hb haS hbS hord ↦ by
            obtain ⟨pre, mid', suf', hord_eq⟩ := hord
            have ha_sm : a = s ∨ a = t := by
              rw [hP_eq] at ha
              simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
                or_false] at ha
              rcases ha with rfl | hxm | rfl
              · exact Or.inl rfl
              · exact absurd haS (hmid_av a hxm)
              · exact Or.inr rfl
            have hb_sm : b = s ∨ b = t := by
              rw [hP_eq] at hb
              simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
                or_false] at hb
              rcases hb with rfl | hxm | rfl
              · exact Or.inl rfl
              · exact absurd hbS (hmid_av b hxm)
              · exact Or.inr rfl
            have hab_ne : a ≠ b := by
              intro hab; subst hab
              have hnd := hP.1; rw [hord_eq, List.nodup_append] at hnd
              exact hnd.2.2 a (by simp) a (by simp) rfl
            rcases ha_sm with rfl | rfl
            · rcases hb_sm with rfl | rfl
              · exact absurd rfl hab_ne
              · exact ⟨0, 1, Nat.zero_lt_one, le_rfl, rfl, rfl⟩
            · rcases hb_sm with rfl | rfl
              · exfalso
                have hnd := hP.1
                have hhd := hP.2.1
                rw [hord_eq] at hhd hnd
                cases pre with
                | nil =>
                  simp only [List.nil_append, List.cons_append, List.head?_cons,
                    Option.some.injEq] at hhd
                  exact hne hhd.symm
                | cons c cs =>
                  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
                  subst c
                  have hnd' := (List.nodup_cons.mp hnd).1
                  exact hnd' (by simp)
              · exact absurd rfl hab_ne,
          by simp⟩
      · have hP'_len : (m :: suf).length ≤ L := by
          have : P.length = (s :: mid).length + (m :: suf).length := by
            rw [hPsplit, List.length_append]
          simp only [List.length_cons] at this ⊢
          omega
        obtain ⟨k', u', R', hk1, hu0', huk', huS', hu_inj', hR', hR'_mem, hcovS', hcovN',
          hdisj', hord', hpar'⟩ := ih m t (m :: suf) hP'_len hP' hmS ht hmt
        have hPnd : P.Nodup := hP.1
        rw [hPsplit, List.nodup_append] at hPnd
        have hdisj_smid_P' : ∀ x ∈ s :: mid, x ∉ m :: suf := fun x hx hmem ↦
          hPnd.2.2 x hx x hmem rfl
        have hu'_memP' : ∀ j ≤ k', u' j ∈ m :: suf := by
          intro j hj
          rcases Nat.eq_or_lt_of_le hj with rfl | hlt
          · rw [huk']; exact isDipath_end_mem hP'
          · exact hR'_mem j hlt (u' j) (isDipath_start_mem (hR' j hlt).1)
        let u : ℕ → Fin n := fun i ↦ if i = 0 then s else u' (i - 1)
        let R : ℕ → List (Fin n) := fun i ↦ if i = 0 then (s :: mid) ++ [m] else R' (i - 1)
        refine ⟨k' + 1, u, R, by omega, rfl, by simp [u, huk'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact hs
          | succ i' => exact huS' i' (by omega)
        · intro i j hi hj heq
          cases i with
          | zero =>
            cases j with
            | zero => rfl
            | succ j' =>
              exfalso
              simp only [u, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at heq
              have hmem : u' j' ∈ m :: suf := hu'_memP' j' (by omega)
              exact hdisj_smid_P' s (by simp) (heq ▸ hmem)
          | succ i' =>
            cases j with
            | zero =>
              exfalso
              simp only [u, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at heq
              have hmem : u' i' ∈ m :: suf := hu'_memP' i' (by omega)
              exact hdisj_smid_P' s (by simp) (heq.symm ▸ hmem)
            | succ j' =>
              exact congrArg Nat.succ (hu_inj' i' j' (by omega) (by omega) heq)
        · intro i hi
          cases i with
          | zero =>
            simpa [u, R, hu0'] using And.intro hR0 hR0_int
          | succ i' =>
            simpa [u, R] using hR' i' (by omega)
        · intro i hi x hx
          rw [hPsplit, List.mem_append]
          cases i with
          | zero =>
            simp only [R, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
            rcases hx with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr (by simp)
          | succ i' =>
            exact Or.inr (hR'_mem i' (by omega) x (by simpa [R] using hx))
        · intro x hx hxS
          rw [hPsplit, List.mem_append] at hx
          rcases hx with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | hxm
            · exact ⟨0, by omega, rfl⟩
            · exact absurd hxS (hmid_av x hxm)
          · obtain ⟨i', hi', rfl⟩ := hcovS' x h2 hxS
            exact ⟨i' + 1, by omega, rfl⟩
        · intro x hx hxN
          rw [hPsplit, List.mem_append] at hx
          rcases hx with h1 | h2
          · exact ⟨0, by omega, by simp only [R, ↓reduceIte, List.mem_append]; exact Or.inl h1⟩
          · obtain ⟨i', hi', hxR'⟩ := hcovN' x h2 hxN
            exact ⟨i' + 1, by omega, by simpa [R] using hxR'⟩
        · intro i₁ i₂ h1 h2 hne' x hxN hx1 hx2
          cases i₁ with
          | zero =>
            cases i₂ with
            | zero => exact hne' rfl
            | succ j' =>
              simp only [R, ↓reduceIte, List.mem_append, List.mem_singleton] at hx1
              rcases hx1 with hsm | rfl
              · exact hdisj_smid_P' x hsm (hR'_mem j' (by omega) x (by simpa [R] using hx2))
              · exact hxN hmS
          | succ i' =>
            cases i₂ with
            | zero =>
              simp only [R, ↓reduceIte, List.mem_append, List.mem_singleton] at hx2
              rcases hx2 with hsm | rfl
              · exact hdisj_smid_P' x hsm (hR'_mem i' (by omega) x (by simpa [R] using hx1))
              · exact hxN hmS
            | succ j' =>
              exact hdisj' i' j' (by omega) (by omega) (fun h ↦ hne' (congrArg Nat.succ h))
                x hxN (by simpa [R] using hx1) (by simpa [R] using hx2)
        · intro a b ha hb haS hbS hord
          obtain ⟨pre, mid', suf', hord_eq⟩ := hord
          by_cases has : a = s
          · subst has
            have hb_P' : b ∈ m :: suf := by
              rw [hPsplit, List.mem_append] at hb
              rcases hb with hsm | hms
              · rcases List.mem_cons.mp hsm with rfl | hmid
                · exfalso
                  have hnd := hP.1; rw [hord_eq, List.nodup_append] at hnd
                  exact hnd.2.2 b (by simp) b (by simp) rfl
                · exact absurd hbS (hmid_av b hmid)
              · exact hms
            obtain ⟨j', hj', rfl⟩ := hcovS' b hb_P' hbS
            exact ⟨0, j' + 1, Nat.zero_lt_succ j', by omega, rfl, rfl⟩
          · have ha_P' : a ∈ m :: suf := by
              rw [hPsplit, List.mem_append] at ha
              rcases ha with hsm | hms
              · rcases List.mem_cons.mp hsm with rfl | hmid
                · exact absurd rfl has
                · exact absurd haS (hmid_av a hmid)
              · exact hms
            have hb_P' : b ∈ m :: suf := by
              rw [hPsplit, List.mem_append] at hb
              rcases hb with hsm | hms
              · rcases List.mem_cons.mp hsm with rfl | hmid
                · exfalso
                  -- `b = s` cannot appear after `a ∈ m :: suf` since `s` is the head of `P`!
                  have hhd := hP.2.1
                  rw [hord_eq] at hhd
                  cases pre with
                  | nil =>
                    simp only [List.nil_append, List.cons_append, List.head?_cons,
                      Option.some.injEq] at hhd
                    exact has hhd
                  | cons c cs =>
                    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
                    subst c
                    have hnd := hP.1; rw [hord_eq] at hnd
                    exact (List.nodup_cons.mp hnd).1 (by simp)
                · exact absurd hbS (hmid_av b hmid)
              · exact hms
            -- Since `s :: mid` is disjoint from `m :: suf` and `a ∈ m :: suf`, `s :: mid` is a
            -- prefix of `pre`, so `m :: suf = pre' ++ a :: mid' ++ b :: suf'`.
            have hord_P' : ∃ pre' mid'' suf'', m :: suf = pre' ++ a :: mid'' ++ b :: suf'' := by
              have hlen_le : (s :: mid).length ≤ pre.length := by
                by_contra hlt
                have hidx : pre.length < (s :: mid).length := by omega
                have h1 : P[pre.length]? = some a := by rw [hord_eq]; simp
                have h2 : P[pre.length]? = some ((s :: mid)[pre.length]) := by
                  rw [hPsplit, List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
                have ha_sm : a = (s :: mid)[pre.length] := Option.some.inj (h1.symm.trans h2)
                exact hdisj_smid_P' a (ha_sm ▸ List.getElem_mem hidx) ha_P'
              have hdrop : m :: suf = (pre.drop (s :: mid).length) ++ a :: mid' ++ b :: suf' := by
                have heq_drop := congrArg (List.drop (s :: mid).length) (hPsplit.symm.trans hord_eq)
                rw [List.drop_left] at heq_drop
                rw [List.append_assoc, List.drop_append_of_le_length hlen_le,
                  ← List.append_assoc] at heq_drop
                exact heq_drop
              exact ⟨pre.drop (s :: mid).length, mid', suf', hdrop⟩
            obtain ⟨i', j', hij', hj', rfl, rfl⟩ := hord' a b ha_P' hb_P' haS hbS hord_P'
            exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hij', by omega, rfl, rfl⟩
        · have hfold_shift : ∀ (m : ℕ) (init : ZMod 2) (g : ℕ → ZMod 2),
              (List.range m).foldl (fun acc i ↦ acc + g i) init =
                init + (List.range m).foldl (fun acc i ↦ acc + g i) 0 := by
            intro m
            induction m with
            | zero => intro init _; simp
            | succ m ihm =>
              intro init g
              simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              rw [ihm init g, ihm 0 g, zero_add, add_assoc]
          rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, zero_add]
          simp only [R, ↓reduceIte, Nat.succ_ne_zero, Nat.succ_sub_one]
          rw [hfold_shift k' (pathParity ((s :: mid) ++ [m])) (fun i ↦ pathParity (R' i)),
            ← hpar', hpar_split]
  exact haux P.length s t P le_rfl hP hs ht hne

/-! ### 4. Connected-component localization for internal-visiting segments -/

/-- Any simple dipath `R` of length `≥ 2` from `u` to `v` whose strictly internal vertices all lie
in `C \ sepFinset code'` has ALL of its strictly internal vertices in a single connected component
`compFinset code' r'` with `r' ∈ C` and `isMinCompRep code' r' = true`. -/
theorem segment_internals_in_single_comp {w n : ℕ} {adj : List Bool}
    {v₁ v₂ v₃ v₄ code r code' : ℕ} {u v : Fin n} {R : List (Fin n)}
    (hvalid : validChildSep w n adj v₁ v₂ v₃ v₄ code r code' = true)
    (hR : (digraphOfBits n adj).IsDipath u v R)
    (hRlen : 2 < R.length)
    (hRint : ∀ x ∈ R, x ≠ u → x ≠ v →
      x ∈ compFinset w n adj v₁ v₂ v₃ v₄ code r \ sepFinset w n v₁ v₂ v₃ v₄ code') :
    ∃ r' : Fin n,
      (compMask w n adj v₁ v₂ v₃ v₄ code r).getD r'.val false = true ∧
      isMinCompRep w n adj v₁ v₂ v₃ v₄ code' r'.val = true ∧
      ∀ x ∈ R, x ≠ u → x ≠ v → x ∈ compFinset w n adj v₁ v₂ v₃ v₄ code' r'.val := by
  -- Extract the strictly internal list `mid` from `R = u :: mid ++ [v]`.
  obtain ⟨a, rest, hRc⟩ := List.exists_cons_of_ne_nil (isDipath_ne_nil hR)
  have hau : a = u := Option.some.inj (by simpa [hRc] using hR.2.1)
  subst a
  have hrest_ne : rest ≠ [] := by
    intro h; subst h; rw [hRc] at hRlen; simp at hRlen
  have hrest_last : rest.getLast hrest_ne = v := by
    have : rest.getLast? = some v := by
      cases rest with
      | nil => exact absurd rfl hrest_ne
      | cons _ _ => simpa [hRc] using hR.2.2.1
    rw [List.getLast?_eq_some_getLast hrest_ne] at this
    exact Option.some.inj this
  let mid := rest.dropLast
  have hR_eq : R = u :: (mid ++ [v]) := by
    rw [hRc, show rest = mid ++ [v] by
      conv_lhs => rw [← List.dropLast_append_getLast hrest_ne, hrest_last]]
  have hmid_ne : mid ≠ [] := by
    intro h
    have : R.length = 2 := by rw [hR_eq, h]; simp
    omega
  have hmid_inCS : ∀ x ∈ mid,
      x ∈ compFinset w n adj v₁ v₂ v₃ v₄ code r \ sepFinset w n v₁ v₂ v₃ v₄ code' := by
    intro x hx
    have hxR : x ∈ R := by rw [hR_eq]; simp [hx]
    have hnd := hR.1; rw [hR_eq] at hnd
    have hxu : x ≠ u := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h ▸ hx])
    have hxv : x ≠ v := fun h ↦ by
      have hnd2 := (List.nodup_cons.mp hnd).2
      rw [List.nodup_append] at hnd2
      exact hnd2.2.2 x hx v (by simp) h
    exact hRint x hxR hxu hxv
  -- Every pair of vertices in `mid` is connected by a walk in `H` whose support lies inside `mid`.
  have hmid_chain : mid.IsChain (digraphOfBits n adj).Adj := by
    have hc := hR.2.2.2; rw [hR_eq] at hc
    exact (List.isChain_cons.mp hc).2.left_of_append
  have hmid_nd : mid.Nodup := by
    have hnd := hR.1; rw [hR_eq] at hnd
    exact (List.nodup_cons.mp hnd).2.of_append_left
  have hmid_walk' : ∀ (l : List (Fin n)), l.Nodup → l.IsChain (digraphOfBits n adj).Adj →
      ∀ y z, l.head? = some y → z ∈ l →
      ∃ p : (underlyingGraph (digraphOfBits n adj)).Walk y z, ∀ a ∈ p.support, a ∈ l := by
    intro l
    induction l with
    | nil => intro _ _ _ _ h; simp at h
    | cons c cs ih =>
      intro hnd hc y z hhd hz
      have hcy : c = y := Option.some.inj hhd
      subst hcy
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨.nil, fun a ha ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha; simp [ha]⟩
      · cases cs with
        | nil => cases hz'
        | cons d ds =>
          have hcd : (digraphOfBits n adj).Adj c d := (List.isChain_cons_cons.mp hc).1
          have hne_cd : c ≠ d := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
          have hadj : (underlyingGraph (digraphOfBits n adj)).Adj c d := ⟨hne_cd, Or.inl hcd⟩
          obtain ⟨q, hq⟩ :=
            ih (List.nodup_cons.mp hnd).2 (List.isChain_cons_cons.mp hc).2 d z rfl hz'
          refine ⟨.cons hadj q, fun a ha ↦ ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
          rw [List.mem_cons]
          rcases ha with rfl | ha'
          · exact Or.inl rfl
          · exact Or.inr (hq a ha')
  let y := mid.head hmid_ne
  have hy_mem : y ∈ mid := List.head_mem hmid_ne
  have hy_CS := hmid_inCS y hy_mem
  have hy_D : y ∈ compFinset w n adj v₁ v₂ v₃ v₄ code' y.val :=
    mem_compFinset_self (Finset.mem_sdiff.mp hy_CS).2
  let D := compFinset w n adj v₁ v₂ v₃ v₄ code' y.val
  let r' : Fin n := D.min' ⟨y, hy_D⟩
  have hr'_D : r' ∈ D := Finset.min'_mem D ⟨y, hy_D⟩
  have hD_eq : compFinset w n adj v₁ v₂ v₃ v₄ code' r'.val = D := compFinset_eq_of_mem hr'_D
  have hr'_sub : D ⊆ compFinset w n adj v₁ v₂ v₃ v₄ code r \ sepFinset w n v₁ v₂ v₃ v₄ code' :=
    compFinset_subset_of_validChildSep hvalid y.isLt
      (mem_compFinset_iff.mp (Finset.mem_sdiff.mp hy_CS).1)
  have hr'_CS := hr'_sub hr'_D
  refine ⟨r', mem_compFinset_iff.mp (Finset.mem_sdiff.mp hr'_CS).1, ?_, ?_⟩
  · rw [isMinCompRep_eq_true_iff]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · have hr'_notS' := (Finset.mem_sdiff.mp hr'_CS).2
      rw [mem_sepFinset_iff] at hr'_notS'
      exact Bool.eq_false_iff.mpr hr'_notS'
    · by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      have ha_lt : a < n := lt_trans ha r'.isLt
      have ha_D : (⟨a, ha_lt⟩ : Fin n) ∈ D := by
        rw [← hD_eq]
        exact mem_compFinset_iff.mpr htrue
      have hle : r' ≤ ⟨a, ha_lt⟩ := Finset.min'_le D ⟨a, ha_lt⟩ ha_D
      exact absurd hle (not_le_of_gt ha)
  · intro x hx hxu hxv
    have hx_mid : x ∈ mid := by
      rw [hR_eq] at hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hxm | rfl
      · exact absurd rfl hxu
      · exact hxm
      · exact absurd rfl hxv
    have hy_hd : mid.head? = some y := List.head?_eq_some_head hmid_ne
    obtain ⟨p, hp⟩ := hmid_walk' mid hmid_nd hmid_chain y x hy_hd hx_mid
    rw [hD_eq]
    exact mem_compFinset_iff.mpr ((compMask_getD_eq_true_iff (r := y) (u := x)).mpr
      ⟨p, fun z hz ↦ (Finset.mem_sdiff.mp (hmid_inCS z (hp z hz))).2⟩)

/-- Same localization for the root separator `code` (no parent component `C` needed). -/
theorem segment_internals_in_root_comp {w n : ℕ} {adj : List Bool}
    {v₁ v₂ v₃ v₄ code : ℕ} {u v : Fin n} {R : List (Fin n)}
    (hR : (digraphOfBits n adj).IsDipath u v R)
    (hRlen : 2 < R.length)
    (hRint : ∀ x ∈ R, x ≠ u → x ≠ v → x ∉ sepFinset w n v₁ v₂ v₃ v₄ code) :
    ∃ r' : Fin n,
      isMinCompRep w n adj v₁ v₂ v₃ v₄ code r'.val = true ∧
      ∀ x ∈ R, x ≠ u → x ≠ v → x ∈ compFinset w n adj v₁ v₂ v₃ v₄ code r'.val := by
  obtain ⟨a, rest, hRc⟩ := List.exists_cons_of_ne_nil (isDipath_ne_nil hR)
  have hau : a = u := Option.some.inj (by simpa [hRc] using hR.2.1)
  subst a
  have hrest_ne : rest ≠ [] := by intro h; subst h; rw [hRc] at hRlen; simp at hRlen
  have hrest_last : rest.getLast hrest_ne = v := by
    have : rest.getLast? = some v := by
      cases rest with
      | nil => exact absurd rfl hrest_ne
      | cons _ _ => simpa [hRc] using hR.2.2.1
    rw [List.getLast?_eq_some_getLast hrest_ne] at this
    exact Option.some.inj this
  let mid := rest.dropLast
  have hR_eq : R = u :: (mid ++ [v]) := by
    rw [hRc, show rest = mid ++ [v] by
      conv_lhs => rw [← List.dropLast_append_getLast hrest_ne, hrest_last]]
  have hmid_ne : mid ≠ [] := by
    intro h
    have : R.length = 2 := by rw [hR_eq, h]; simp
    omega
  have hmid_notS : ∀ x ∈ mid, x ∉ sepFinset w n v₁ v₂ v₃ v₄ code := by
    intro x hx
    have hxR : x ∈ R := by rw [hR_eq]; simp [hx]
    have hnd := hR.1; rw [hR_eq] at hnd
    have hxu : x ≠ u := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h ▸ hx])
    have hxv : x ≠ v := fun h ↦ by
      have hnd2 := (List.nodup_cons.mp hnd).2
      rw [List.nodup_append] at hnd2
      exact hnd2.2.2 x hx v (by simp) h
    exact hRint x hxR hxu hxv
  have hmid_chain : mid.IsChain (digraphOfBits n adj).Adj := by
    have hc := hR.2.2.2; rw [hR_eq] at hc
    exact (List.isChain_cons.mp hc).2.left_of_append
  have hmid_nd : mid.Nodup := by
    have hnd := hR.1; rw [hR_eq] at hnd
    exact (List.nodup_cons.mp hnd).2.of_append_left
  have hmid_walk' : ∀ (l : List (Fin n)), l.Nodup → l.IsChain (digraphOfBits n adj).Adj →
      ∀ y z, l.head? = some y → z ∈ l →
      ∃ p : (underlyingGraph (digraphOfBits n adj)).Walk y z, ∀ a ∈ p.support, a ∈ l := by
    intro l
    induction l with
    | nil => intro _ _ _ _ h; simp at h
    | cons c cs ih =>
      intro hnd hc y z hhd hz
      have hcy : c = y := Option.some.inj hhd
      subst hcy
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨.nil, fun a ha ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha; simp [ha]⟩
      · cases cs with
        | nil => cases hz'
        | cons d ds =>
          have hcd : (digraphOfBits n adj).Adj c d := (List.isChain_cons_cons.mp hc).1
          have hne_cd : c ≠ d := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
          have hadj : (underlyingGraph (digraphOfBits n adj)).Adj c d := ⟨hne_cd, Or.inl hcd⟩
          obtain ⟨q, hq⟩ :=
            ih (List.nodup_cons.mp hnd).2 (List.isChain_cons_cons.mp hc).2 d z rfl hz'
          refine ⟨.cons hadj q, fun a ha ↦ ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
          rw [List.mem_cons]
          rcases ha with rfl | ha'
          · exact Or.inl rfl
          · exact Or.inr (hq a ha')
  let y := mid.head hmid_ne
  have hy_D : y ∈ compFinset w n adj v₁ v₂ v₃ v₄ code y.val :=
    mem_compFinset_self (hmid_notS y (List.head_mem hmid_ne))
  let D := compFinset w n adj v₁ v₂ v₃ v₄ code y.val
  let r' : Fin n := D.min' ⟨y, hy_D⟩
  have hr'_D : r' ∈ D := Finset.min'_mem D ⟨y, hy_D⟩
  have hD_eq : compFinset w n adj v₁ v₂ v₃ v₄ code r'.val = D := compFinset_eq_of_mem hr'_D
  have hr'_notS : r' ∉ sepFinset w n v₁ v₂ v₃ v₄ code :=
    Finset.disjoint_left.mp (compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code y.val) hr'_D
  refine ⟨r', ?_, ?_⟩
  · rw [isMinCompRep_eq_true_iff]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rw [mem_sepFinset_iff] at hr'_notS
      exact Bool.eq_false_iff.mpr hr'_notS
    · by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      have ha_lt : a < n := lt_trans ha r'.isLt
      have ha_D : (⟨a, ha_lt⟩ : Fin n) ∈ D := by
        rw [← hD_eq]
        exact mem_compFinset_iff.mpr htrue
      exact absurd (Finset.min'_le D ⟨a, ha_lt⟩ ha_D) (not_le_of_gt ha)
  · intro x hx hxu hxv
    have hx_mid : x ∈ mid := by
      rw [hR_eq] at hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hxm | rfl
      · exact absurd rfl hxu
      · exact hxm
      · exact absurd rfl hxv
    obtain ⟨p, hp⟩ := hmid_walk' mid hmid_nd hmid_chain y x (List.head?_eq_some_head hmid_ne) hx_mid
    rw [hD_eq]
    exact mem_compFinset_iff.mpr ((compMask_getD_eq_true_iff (r := y) (u := x)).mpr
      ⟨p, fun z hz ↦ hmid_notS z (hp z hz)⟩)

/-! ### 5. Completeness of `mergeMasks`, `projectMask`, `combineChildren`, `stepRow`, `rootMask` -/

theorem mergeMasks_getD_eq_true_of {w pid₁ pid₂ : ℕ} {m₁ m₂ : List Bool}
    (hp1 : pid₁ < profileCard w) (hp2 : pid₂ < profileCard w)
    (h1 : m₁.getD pid₁ false = true) (h2 : m₂.getD pid₂ false = true)
    (hcan : canMergePid w pid₁ pid₂ = true) :
    (mergeMasks w m₁ m₂).getD (mergePid w pid₁ pid₂) false = true := by
  have hlt : mergePid w pid₁ pid₂ < profileCard w :=
    packProfile_lt w fun i _ ↦ by split_ifs <;> exact pSlotVal_lt ..
  rw [mergeMasks_getD_eq_true_iff]
  exact ⟨hlt, pid₁, hp1, h1, pid₂, hp2, h2, hcan, rfl⟩

theorem projectMask_getD_eq_true_of {w n v₁ v₂ v₃ v₄ code' code pid' : ℕ}
    {cm m' : List Bool} (hp' : pid' < profileCard w) (hm' : m'.getD pid' false = true)
    (hvalid : projectPidValid w n v₁ v₂ v₃ v₄ code' code pid' cm = true) :
    (projectMask w n v₁ v₂ v₃ v₄ code' code cm m').getD
      (projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm) false = true := by
  have hlt : projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm < profileCard w := by
    rw [projectPidValid_eq_true_iff] at hvalid
    exact (isValidPid_elim hvalid.2.2).1
  rw [projectMask_getD_eq_true_iff]
  exact ⟨hlt, pid', hp', hm', hvalid, rfl⟩

/-- `stepRow` is monotone with respect to `cur`, `bm`, and any `validChildSep` branch. -/
theorem stepRow_getD_of_cur {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code r pid : ℕ}
    {table : List Bool} (hpid : pid < profileCard w)
    (hcur : (tableRow w n table code r).getD pid false = true) :
    (stepRow w n adj v₁ v₂ v₃ v₄ code r table).getD pid false = true := by
  have hfold : ∀ m, ∀ (init : List Bool), init.getD pid false = true →
      ((List.range m).foldl
        (fun acc code' ↦
          if validChildSep w n adj v₁ v₂ v₃ v₄ code r code' then
            let combined := combineChildren w n adj v₁ v₂ v₃ v₄ code r code' table
            let proj := projectMask w n v₁ v₂ v₃ v₄ code' code
              (compMask w n adj v₁ v₂ v₃ v₄ code r) combined
            let merged := mergeMasks w (baseMask w n adj v₁ v₂ v₃ v₄ code) proj
            (List.range (profileCard w)).map fun p ↦ acc.getD p false || merged.getD p false
          else acc)
        init).getD pid false = true := by
    intro m
    induction m with
    | zero => intro init hinit; exact hinit
    | succ m ih =>
      intro init hinit
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs with hvc
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpid,
          Option.map_some, Option.getD_some, Bool.or_eq_true]
        left
        simpa [List.getD_eq_getElem?_getD] using ih init hinit
      · exact ih init hinit
  refine hfold (n ^ (w + 1)) _ ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpid,
    Option.map_some, Option.getD_some, Bool.or_eq_true]
  exact Or.inl (by simpa [List.getD_eq_getElem?_getD] using hcur)

theorem stepRow_getD_of_branch {w n : ℕ} {adj : List Bool}
    {v₁ v₂ v₃ v₄ code r code' pid : ℕ} {table : List Bool}
    (hcode' : code' < n ^ (w + 1)) (hpid : pid < profileCard w)
    (hvc : validChildSep w n adj v₁ v₂ v₃ v₄ code r code' = true)
    (hmerged : (mergeMasks w (baseMask w n adj v₁ v₂ v₃ v₄ code)
      (projectMask w n v₁ v₂ v₃ v₄ code' code (compMask w n adj v₁ v₂ v₃ v₄ code r)
        (combineChildren w n adj v₁ v₂ v₃ v₄ code r code' table))).getD pid false = true) :
    (stepRow w n adj v₁ v₂ v₃ v₄ code r table).getD pid false = true := by
  let stepFn := fun (acc : List Bool) (c' : ℕ) ↦
    if validChildSep w n adj v₁ v₂ v₃ v₄ code r c' then
      let combined := combineChildren w n adj v₁ v₂ v₃ v₄ code r c' table
      let proj := projectMask w n v₁ v₂ v₃ v₄ c' code
        (compMask w n adj v₁ v₂ v₃ v₄ code r) combined
      let merged := mergeMasks w (baseMask w n adj v₁ v₂ v₃ v₄ code) proj
      (List.range (profileCard w)).map fun p ↦ acc.getD p false || merged.getD p false
    else acc
  have hkeep : ∀ (l : List ℕ) (acc : List Bool), acc.getD pid false = true →
      (l.foldl stepFn acc).getD pid false = true := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a as ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      dsimp only [stepFn]
      split_ifs
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpid,
          Option.map_some, Option.getD_some, Bool.or_eq_true]
        exact Or.inl (by simpa [List.getD_eq_getElem?_getD] using h)
      · exact h
  have hhit : ∀ m, code' < m → ∀ (init : List Bool),
      ((List.range m).foldl stepFn init).getD pid false = true := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hlt init
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact hkeep [m] _ (ih hlt' init)
      · dsimp only [stepFn]
        simp only [hvc, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hpid, Option.map_some, Option.getD_some, Bool.or_eq_true]
        exact Or.inr (by simpa [List.getD_eq_getElem?_getD] using hmerged)
  exact hhit (n ^ (w + 1)) hcode' _

/-- `stepTable` preserves every previously set bit `(code, r, pid)`. -/
theorem stepTable_mono_bit {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code r pid : ℕ}
    {table : List Bool} (hcode : code < n ^ (w + 1)) (hr : r < n) (hpid : pid < profileCard w)
    (hbit : table.getD ((code * n + r) * profileCard w + pid) false = true) :
    (stepTable w n adj v₁ v₂ v₃ v₄ table).getD
      ((code * n + r) * profileCard w + pid) false = true := by
  have hpc : 0 < profileCard w := pow_pos (valBase_pos w) _
  have hn : 0 < n := by omega
  have hcell : code * n + r < n ^ (w + 1) * n := by
    calc code * n + r < code * n + n := Nat.add_lt_add_left hr _
      _ = (code + 1) * n := by ring
      _ ≤ n ^ (w + 1) * n := Nat.mul_le_mul_right n hcode
  have hidx : (code * n + r) * profileCard w + pid < n ^ (w + 1) * n * profileCard w := by
    calc (code * n + r) * profileCard w + pid
        < (code * n + r) * profileCard w + profileCard w := Nat.add_lt_add_left hpid _
      _ = (code * n + r + 1) * profileCard w := by ring
      _ ≤ n ^ (w + 1) * n * profileCard w := Nat.mul_le_mul_right _ hcell
  have hdiv_pc : ((code * n + r) * profileCard w + pid) / profileCard w = code * n + r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpc, Nat.div_eq_of_lt hpid, Nat.zero_add]
  have hdiv_n : (code * n + r) / n = code := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod_n : (code * n + r) % n = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hmod_pc : ((code * n + r) * profileCard w + pid) % profileCard w = pid := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpid]
  rw [stepTable_getD_eq_true_iff hcode hr hpid]
  have hrow : (tableRow w n table code r).getD pid false = true :=
    tableRow_getD_eq_true_iff.mpr ⟨hpid, hbit⟩
  exact stepRow_getD_of_cur hpid hrow

/-- General fold completeness for combining a base profile `pid₀` with pairwise-disjoint component
profiles `pidComp r'` filtered by `pred : ℕ → Bool` (used for both `combineChildren` and
`rootMask`). -/
theorem fold_mergeMasks_complete {w n : ℕ} (pred : ℕ → Bool)
    (row : ℕ → List Bool) (bm : List Bool)
    (pid₀ : ℕ) (hpid₀ : pid₀ < profileCard w) (hbm₀ : bm.getD pid₀ false = true)
    (pidComp : ℕ → ℕ) (hpidC : ∀ r' < n, pred r' = true → pidComp r' < profileCard w)
    (hrowC : ∀ r' < n, pred r' = true → (row r').getD (pidComp r') false = true)
    (hdisj_src : ∀ i < w + 5,
      (pSlotVal w pid₀ i ≠ 0 → ∀ r' < n, pred r' = true → pSlotVal w (pidComp r') i = 0) ∧
      (∀ r₁ < n, ∀ r₂ < n, pred r₁ = true → pred r₂ = true → r₁ ≠ r₂ →
        pSlotVal w (pidComp r₁) i ≠ 0 → pSlotVal w (pidComp r₂) i = 0))
    (hdisj_tgt : ∀ i₁ < w + 5, ∀ i₂ < w + 5,
      (pSlotVal w pid₀ i₁ ≠ 0 → ∀ r' < n, pred r' = true → pSlotVal w (pidComp r') i₂ ≠ 0 →
        (pSlotVal w pid₀ i₁ - 1) / 2 ≠ (pSlotVal w (pidComp r') i₂ - 1) / 2) ∧
      (∀ r₁ < n, ∀ r₂ < n, pred r₁ = true → pred r₂ = true → r₁ ≠ r₂ →
        pSlotVal w (pidComp r₁) i₁ ≠ 0 → pSlotVal w (pidComp r₂) i₂ ≠ 0 →
        (pSlotVal w (pidComp r₁) i₁ - 1) / 2 ≠ (pSlotVal w (pidComp r₂) i₂ - 1) / 2)) :
    let pidTot := packProfile w fun i ↦
      if pSlotVal w pid₀ i ≠ 0 then pSlotVal w pid₀ i
      else (List.range n).foldl
        (fun a r' ↦ if pred r' && decide (pSlotVal w (pidComp r') i ≠ 0)
          then pSlotVal w (pidComp r') i else a) 0
    ((List.range n).foldl
      (fun acc r' ↦ if pred r' then mergeMasks w acc (row r') else acc) bm).getD
        pidTot false = true := by
  let partVal (m i : ℕ) : ℕ :=
    if pSlotVal w pid₀ i ≠ 0 then pSlotVal w pid₀ i
    else (List.range m).foldl
      (fun a r' ↦ if pred r' && decide (pSlotVal w (pidComp r') i ≠ 0)
        then pSlotVal w (pidComp r') i else a) 0
  have hpart_spec : ∀ m ≤ n, ∀ i < w + 5,
      partVal m i < valBase w ∧
      (partVal m i = 0 ↔
        pSlotVal w pid₀ i = 0 ∧ ∀ r' < m, pred r' = true → pSlotVal w (pidComp r') i = 0) ∧
      (partVal m i ≠ 0 →
        partVal m i = pSlotVal w pid₀ i ∨
        ∃ r' < m, pred r' = true ∧ pSlotVal w (pidComp r') i ≠ 0 ∧
          partVal m i = pSlotVal w (pidComp r') i) := by
    intro m hm i hi
    induction m with
    | zero =>
      dsimp only [partVal]
      split_ifs with h0
      · exact ⟨pSlotVal_lt .., ⟨fun h ↦ absurd h h0, fun h ↦ absurd h.1 h0⟩, fun _ ↦ Or.inl rfl⟩
      · have h0' : pSlotVal w pid₀ i = 0 := not_not.mp h0
        exact ⟨valBase_pos w, ⟨fun _ ↦ ⟨h0', fun _ h ↦ by omega⟩, fun _ ↦ rfl⟩,
          fun h ↦ absurd rfl h⟩
    | succ m ihm =>
      obtain ⟨hlt, hzero, hsrc⟩ := ihm (by omega)
      dsimp only [partVal] at hlt hzero hsrc ⊢
      by_cases h0 : pSlotVal w pid₀ i = 0
      · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil] at hlt hzero hsrc ⊢
        by_cases hstep : pred m = true ∧ pSlotVal w (pidComp m) i ≠ 0
        · have hcondT : (pred m && decide (pSlotVal w (pidComp m) i ≠ 0)) = true := by
            simp [hstep.1, hstep.2]
          simp only [hcondT, ↓reduceIte]
          refine ⟨pSlotVal_lt ..,
            ⟨fun h ↦ absurd h hstep.2, fun h ↦ absurd (h.2 m (by omega) hstep.1) hstep.2⟩,
            fun _ ↦ Or.inr ⟨m, by omega, hstep.1, hstep.2, rfl⟩⟩
        · have hcondF : (pred m && decide (pSlotVal w (pidComp m) i ≠ 0)) = false := by
            cases hp : pred m
            · simp
            · simp only [Bool.true_and, decide_eq_false_iff_not, not_not]
              by_contra hne; exact hstep ⟨hp, hne⟩
          simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hlt, ?_, fun hne ↦ ?_⟩
          · rw [hzero]
            refine ⟨fun ⟨h0', hall⟩ ↦ ⟨h0', fun r' hr' hpr ↦ ?_⟩,
              fun ⟨h0', hall⟩ ↦ ⟨h0', fun r' hr' hpr ↦ hall r' (by omega) hpr⟩⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt' | rfl
            · exact hall r' hlt' hpr
            · by_contra hne'; exact hstep ⟨hpr, hne'⟩
          · rcases hsrc hne with heq | ⟨r', hr', hpr, hne', heq⟩
            · exact Or.inl heq
            · exact Or.inr ⟨r', by omega, hpr, hne', heq⟩
      · split_ifs with hne0
        · exact ⟨pSlotVal_lt .., ⟨fun h ↦ absurd h hne0, fun h ↦ absurd h.1 hne0⟩,
            fun _ ↦ Or.inl rfl⟩
        · exact absurd h0 hne0
  have hfold : ∀ m ≤ n,
      ((List.range m).foldl
        (fun acc r' ↦ if pred r' then mergeMasks w acc (row r') else acc) bm).getD
        (packProfile w (partVal m)) false = true := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : packProfile w (partVal 0) = pid₀ := by
        refine pid_ext w (packProfile_lt w fun i hi ↦ (hpart_spec 0 (Nat.zero_le n) i hi).1)
          hpid₀ ?_
        intro i hi
        rw [pSlotVal_packProfile w (fun j hj ↦ (hpart_spec 0 (Nat.zero_le n) j hj).1) hi]
        dsimp only [partVal]; split_ifs with h0
        · rfl
        · exact (not_not.mp h0).symm
      rw [heq]; simpa using hbm₀
    | succ m ih =>
      intro hm
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpm_lt : packProfile w (partVal m) < profileCard w :=
        packProfile_lt w fun i hi ↦ (hpart_spec m (by omega) i hi).1
      have hpm_dig : ∀ i < w + 5, pSlotVal w (packProfile w (partVal m)) i = partVal m i :=
        fun i hi ↦ pSlotVal_packProfile w (fun j hj ↦ (hpart_spec m (by omega) j hj).1) hi
      by_cases hpred : pred m = true
      · simp only [hpred, ↓reduceIte]
        have hcan : canMergePid w (packProfile w (partVal m)) (pidComp m) = true := by
          rw [canMergePid_eq_true_iff]
          refine ⟨fun i hi ↦ ?_, fun i₁ hi1 ↦ ?_⟩
          · rw [hpm_dig i hi]
            by_cases h0 : partVal m i = 0
            · exact Or.inl h0
            · right
              rcases (hpart_spec m (by omega) i hi).2.2 h0 with heq | ⟨r', hr', hpr, hne', _⟩
              · exact (hdisj_src i hi).1 (heq ▸ h0) m hm hpred
              · exact (hdisj_src i hi).2 r' (by omega) m hm hpr hpred (by omega) hne'
          · rw [hpm_dig i₁ hi1]
            by_cases h0 : partVal m i₁ = 0
            · exact Or.inl h0
            · right; intro i₂ hi2
              by_cases h2 : pSlotVal w (pidComp m) i₂ = 0
              · exact Or.inl h2
              · right
                rcases (hpart_spec m (by omega) i₁ hi1).2.2 h0 with heq | ⟨r', hr', hpr, hne', heq⟩
                · rw [heq]; exact (hdisj_tgt i₁ hi1 i₂ hi2).1 (heq ▸ h0) m hm hpred h2
                · rw [heq]
                  exact (hdisj_tgt i₁ hi1 i₂ hi2).2 r' (by omega) m hm hpr hpred (by omega) hne' h2
        have hmeq : mergePid w (packProfile w (partVal m)) (pidComp m) =
            packProfile w (partVal (m + 1)) := by
          refine pid_ext w
            (packProfile_lt w fun i _ ↦ by split_ifs <;> exact pSlotVal_lt ..)
            (packProfile_lt w fun i hi ↦ (hpart_spec (m + 1) hm i hi).1) fun i hi ↦ ?_
          rw [pSlotVal_packProfile w (fun j hj ↦ (hpart_spec (m + 1) hm j hj).1) hi]
          have hd1 : pSlotVal w (mergePid w (packProfile w (partVal m)) (pidComp m)) i =
              if partVal m i = 0 then pSlotVal w (pidComp m) i else partVal m i := by
            rw [mergePid_eq_packProfile]
            rw [pSlotVal_packProfile w (fun j _ ↦ by
              by_cases h : pSlotVal w (packProfile w (partVal m)) j = 0 <;>
                simp [h, pSlotVal_lt]) hi, hpm_dig i hi]
            by_cases h : partVal m i = 0 <;> simp [h]
          rw [hd1]
          dsimp only [partVal]
          by_cases h0 : pSlotVal w pid₀ i = 0
          · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, List.range_succ,
              List.foldl_append, List.foldl_cons, List.foldl_nil]
            by_cases hcm : pSlotVal w (pidComp m) i = 0
            · simp only [hcm, not_true_eq_false, decide_false, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte]
              split_ifs with hz
              · exact hz.symm
              · rfl
            · have hcondT : (pred m && decide (pSlotVal w (pidComp m) i ≠ 0)) = true := by
                simp [hpred, hcm]
              simp only [hcondT, ↓reduceIte]
              have hz : (List.range m).foldl
                  (fun a r' ↦ if (pred r' && decide (pSlotVal w (pidComp r') i ≠ 0)) = true
                    then pSlotVal w (pidComp r') i else a) 0 = 0 := by
                have hspec := (hpart_spec m (by omega) i hi).2.1
                dsimp only [partVal] at hspec
                have hn0 : ¬ pSlotVal w pid₀ i ≠ 0 := not_not.mpr h0
                simp only [hn0, ↓reduceIte] at hspec
                rw [hspec]
                refine ⟨h0, fun r' hr' hpr ↦ ?_⟩
                by_contra hne'
                exact hcm ((hdisj_src i hi).2 r' (by omega) m hm hpr hpred (by omega) hne')
              simp only [hz, ↓reduceIte]
          · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [← hmeq]
        exact mergeMasks_getD_eq_true_of hpm_lt (hpidC m hm hpred) (ih (by omega))
          (hrowC m hm hpred) hcan
      · have hF := Bool.eq_false_iff.mpr hpred
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        have heq : packProfile w (partVal (m + 1)) = packProfile w (partVal m) := by
          refine pid_ext w
            (packProfile_lt w fun i hi ↦ (hpart_spec (m + 1) hm i hi).1) hpm_lt fun i hi ↦ ?_
          rw [pSlotVal_packProfile w (fun j hj ↦ (hpart_spec (m + 1) hm j hj).1) hi, hpm_dig i hi]
          dsimp only [partVal]
          split_ifs with h0
          · rfl
          · simp [List.range_succ, hF]
        rw [heq]; exact ih (by omega)
  exact hfold n le_rfl

/-! ### 6. Bottom-up DP completeness by induction on `|C|` -/

/-- Helper: trace `followStep` along a known valid chain of `k` steps inside `pid'`. -/
theorem followStep_complete_chain {w n v₁ v₂ v₃ v₄ code' code pid' i : ℕ}
    {cm : List Bool} {m : ℕ} (hm1 : 1 ≤ m) (hm_le : m ≤ w + 5)
    (seq : ℕ → ℕ) (pars : ℕ → Bool)
    (hmid : ∀ t < m - 1,
      inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) = false ∧
      cm.getD (slotVal n v₁ v₂ v₃ v₄ code' (seq t)) false = true ∧
      pSlotVal w pid' (seq t) ≠ 0 ∧
      seq (t + 1) = (pSlotVal w pid' (seq t) - 1) / 2 ∧
      pars (t + 1) = xor (pars t) (decide ((pSlotVal w pid' (seq t) - 1) % 2 = 1)))
    (hend_in : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq (m - 1))) = true)
    (hend_ne : canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq (m - 1))) ≠ i) :
    (followStep w n v₁ v₂ v₃ v₄ code' code pid' i cm)^[w + 5]
      ((seq 0, pars 0), (false, true)) =
    ((canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (seq (m - 1))), pars (m - 1)),
      (true, true)) := by
  let f := followStep w n v₁ v₂ v₃ v₄ code' code pid' i cm
  have hf_fixed : ∀ st : (ℕ × Bool) × (Bool × Bool),
      (!st.2.2 || st.2.1) = true → ∀ r, f^[r] st = st := by
    intro st hst r
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply]
      have h1 : f st = st := followStep_of_done_or_not_ok hst
      rw [h1, ihr]
  have haux : ∀ k r (s : ℕ → ℕ) (ps : ℕ → Bool),
      1 ≤ k → k ≤ r →
      (∀ t < k - 1,
        inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (s t)) = false ∧
        cm.getD (slotVal n v₁ v₂ v₃ v₄ code' (s t)) false = true ∧
        pSlotVal w pid' (s t) ≠ 0 ∧
        s (t + 1) = (pSlotVal w pid' (s t) - 1) / 2 ∧
        ps (t + 1) = xor (ps t) (decide ((pSlotVal w pid' (s t) - 1) % 2 = 1))) →
      inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (s (k - 1))) = true →
      canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (s (k - 1))) ≠ i →
      f^[r] ((s 0, ps 0), (false, true)) =
        ((canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (s (k - 1))), ps (k - 1)),
          (true, true)) := by
    intro k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ k ihk =>
      intro r s ps _ hkr hmids hin hne
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [Function.iterate_succ_apply]
      rcases k with _ | k'
      · have h1 : f ((s 0, ps 0), (false, true)) =
            ((canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code' (s 0)), ps 0),
              (true, true)) := by
          dsimp only [f]; rw [followStep_active]; simp [hin, hne]
        rw [h1, hf_fixed _ (by simp) r']
      · obtain ⟨hnotS, hcm0, hv0, hs1, hp1⟩ := hmids 0 (by omega)
        have h1 : f ((s 0, ps 0), (false, true)) = ((s 1, ps 1), (false, true)) := by
          dsimp only [f]; rw [followStep_active]
          dsimp only
          rw [hnotS, hcm0]
          simp [hv0, hs1, hp1]
        rw [h1]
        exact ihk r' (fun t ↦ s (t + 1)) (fun t ↦ ps (t + 1)) (by omega) (by omega)
          (fun t ht ↦ hmids (t + 1) (by omega)) hin hne
  exact haux m (w + 5) seq pars hm1 hm_le hmid hend_in hend_ne

/-- Bridge between `ZMod 2` fold-sum and `Bool` xor-fold. -/
theorem zmod2_foldl_eq_bool_xor (g : ℕ → ZMod 2) :
    ∀ k, (List.range k).foldl (fun acc i ↦ acc + g i) (0 : ZMod 2) =
      if (List.range k).foldl (fun acc i ↦ xor acc (decide (g i = 1))) false then 1 else 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]
    have hzm2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hzm2 (g k) with h0 | h1
    · rw [h0]; cases (List.range k).foldl (fun acc i ↦ acc ^^ decide (g i = 1)) false <;> decide
    · rw [h1]; cases (List.range k).foldl (fun acc i ↦ acc ^^ decide (g i = 1)) false <;> decide


/-- Helper: trace `acceptStep` along a known simple slot chain `s 0 = i₁ → ... → s k = i₄` hitting
`s a = i₂` strictly before `s b = i₃`. -/
theorem acceptStep_complete_walk {w pid i₁ i₂ i₃ i₄ : ℕ} {p : Bool}
    {k a b : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ w + 5) (hab : a < b) (hbk : b ≤ k)
    (seq : ℕ → ℕ) (pars : ℕ → Bool)
    (hs0 : seq 0 = i₁) (hsk : seq k = i₄) (hsa : seq a = i₂) (hsb : seq b = i₃)
    (hinj : ∀ x y, x ≤ k → y ≤ k → seq x = seq y → x = y)
    (hp0 : pars 0 = false) (hpk : pars k = p)
    (hsteps : ∀ t < k,
      pSlotVal w pid (seq t) ≠ 0 ∧
      seq (t + 1) = (pSlotVal w pid (seq t) - 1) / 2 ∧
      pars (t + 1) = xor (pars t) (decide ((pSlotVal w pid (seq t) - 1) % 2 = 1))) :
    let init := (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃)))
    let res := (acceptStep w pid i₁ i₂ i₃ i₄)^[w + 5] init
    (res.2.2 && res.2.1 && res.1.2.1 && res.1.2.2 && decide (res.1.1.2 = p)) = true := by
  let f := acceptStep w pid i₁ i₂ i₃ i₄
  have hf_fixed : ∀ st : ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool),
      (!st.2.2 || st.2.1) = true → ∀ r, f^[r] st = st := by
    intro st hst r
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply]
      have h1 : f st = st := acceptStep_of_done_or_not_ok hst
      rw [h1, ihr]
  have hrun : ∀ t ≤ k,
      f^[t] (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃))) =
        (((seq t, pars t), (decide (a ≤ t), decide (b ≤ t))), (decide (t = k), true)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hne13 : i₁ ≠ i₃ := fun h ↦ by
        have := hinj 0 b (by omega) hbk (hs0.trans (h.trans hsb.symm)); omega
      have h12 : decide (i₁ = i₂) = decide (a ≤ 0) := by
        by_cases ha0 : a = 0
        · subst ha0; simp [← hs0, hsa]
        · have hne12 : i₁ ≠ i₂ := fun h ↦ ha0 (hinj 0 a (by omega) (by omega)
            (hs0.trans (h.trans hsa.symm))).symm
          simp [hne12]; omega
      have hb0 : ¬ b ≤ 0 := by omega
      have hk0 : 0 ≠ k := by omega
      simp [hs0, hp0, hne13, h12, hb0, hk0]
    | succ t iht =>
      intro ht
      rw [Function.iterate_succ_apply', iht (by omega)]
      have htk : t ≠ k := by omega
      simp only [decide_eq_false htk]
      obtain ⟨hv0, hnxt, hpar⟩ := hsteps t (by omega)
      have hne1 : seq (t + 1) ≠ i₁ := fun h ↦ by
        have := hinj (t + 1) 0 ht (by omega) (h.trans hs0.symm); omega
      have hne4 : decide (seq (t + 1) = i₄) = decide (t + 1 = k) := by
        by_cases heq : t + 1 = k
        · subst heq; simp [hsk]
        · have hne : seq (t + 1) ≠ i₄ := fun h ↦ heq (hinj (t + 1) k ht le_rfl (h.trans hsk.symm))
          simp [heq, hne]
      have hs2_eq : (decide (a ≤ t) || decide (seq (t + 1) = i₂)) = decide (a ≤ t + 1) := by
        by_cases h1 : a ≤ t
        · simp [h1, show a ≤ t + 1 by omega]
        · by_cases h2 : a = t + 1
          · subst h2; simp [hsa]
          · have hne2 : seq (t + 1) ≠ i₂ := fun h ↦
              h2 (hinj (t + 1) a ht (by omega) (h.trans hsa.symm)).symm
            have hnot : ¬ a ≤ t + 1 := by omega
            simp [h1, hne2, hnot]
      have hs3_eq : (decide (b ≤ t) || (decide (a ≤ t) && decide (seq (t + 1) = i₃))) =
          decide (b ≤ t + 1) := by
        by_cases h1 : b ≤ t
        · simp [h1, show b ≤ t + 1 by omega]
        · by_cases h2 : b = t + 1
          · subst h2
            have ha_le : a ≤ t := by omega
            simp [h1, ha_le, hsb]
          · have hne3 : seq (t + 1) ≠ i₃ := fun h ↦
              h2 (hinj (t + 1) b ht hbk (h.trans hsb.symm)).symm
            have hnot : ¬ b ≤ t + 1 := by omega
            simp [h1, hne3, hnot]
      have hok_eq : (decide (a ≤ t) || decide (seq (t + 1) ≠ i₃)) = true := by
        by_cases h1 : a ≤ t
        · simp [h1]
        · have hne3 : seq (t + 1) ≠ i₃ := fun h ↦ by
            have := hinj (t + 1) b ht hbk (h.trans hsb.symm); omega
          simp [hne3]
      dsimp only [f]; rw [acceptStep_active]
      simp only [hv0, ↓reduceIte, ← hnxt, ← hpar, decide_eq_true hne1, Bool.true_and, hs2_eq,
        hs3_eq, hok_eq, hne4]
  have hsplit : w + 5 = (w + 5 - k) + k := by omega
  have hres : (acceptStep w pid i₁ i₂ i₃ i₄)^[w + 5]
      (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃))) =
      (((seq k, pars k), (decide (a ≤ k), decide (b ≤ k))), (decide (k = k), true)) := by
    change f^[w + 5] _ = _
    rw [hsplit, Function.iterate_add_apply, hrun k le_rfl, hf_fixed _ (by simp) (w + 5 - k)]
  dsimp only
  rw [hres]
  simp [show a ≤ k by omega, hbk, hpk]

end SeparatorProfileSplit

end Papers.arxiv_2407_00237
