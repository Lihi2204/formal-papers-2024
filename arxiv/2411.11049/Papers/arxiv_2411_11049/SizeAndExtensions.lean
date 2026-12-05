module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CompleteBinaryTree
public import Papers.arxiv_2411_11049.Algorithm

/-!
# Tight Size Bound, Edge Faults, Aggregation, and Recursive-Cost Analysis

Formalization of Claim 6 (`cl:tight-size-bound`, `main.tex:359-370`), Theorem 1(2)
(`thm:FLCA` part 2, `main.tex:193-194`), the Edge Faults remark (`main.tex:201-205`), the
Aggregation property (`main.tex:208-213`), and the exact recursive scan-cost analysis and
caterpillar counterexample for the recursive implementation in Claim 7 (`cl:runtime`,
`main.tex:374-419`).

## Main definitions

* `Papers.arxiv_2411_11049.ReachableAvoidingMixed`,
  `Papers.arxiv_2411_11049.CoversMixed`, `Papers.arxiv_2411_11049.MixedFaultEquiv`:
  connectivity and `f`-fault equivalence under mixed vertex and edge failures.
* `Papers.arxiv_2411_11049.lowerEndpoint`: lower (deeper) endpoint of a tree edge.
* `Papers.arxiv_2411_11049.recursiveScanCost`: exact sum of subset sizes scanned across all
  recursive invocations of Algorithm `A`.
* `Papers.arxiv_2411_11049.caterpillarGraph`, `Papers.arxiv_2411_11049.caterpillarLeaves`:
  `2m`-vertex caterpillar family realizing quadratic recursive scan cost for Algorithm `A`.

## Main results

* `Papers.arxiv_2411_11049.claim_size_bound`: `|FLCA(M, f)| ≤ 2^(f - 1)` for `f ≥ 1`.
* `Papers.arxiv_2411_11049.algFLCA_completeBinaryTreeLeaves`,
  `Papers.arxiv_2411_11049.claim_size_bound_tight`: tightness `|FLCA(M, f)| = 2^(f - 1)` on
  the complete binary tree of height `h ≥ f - 1` with all leaves marked.
* `Papers.arxiv_2411_11049.mixedFaultEquiv_iff_faultEquiv`,
  `Papers.arxiv_2411_11049.theorem_edge_faults_unique_minimal`: mixed vertex-and-edge failures
  yield the exact same `FLCA(M, f)`.
* `Papers.arxiv_2411_11049.algFLCA_aggregation_right`,
  `Papers.arxiv_2411_11049.algFLCA_batch_step`: aggregation identity
  `FLCA(A ∪ B, f) = FLCA(A ∪ FLCA(B, f), f)`.
* `Papers.arxiv_2411_11049.recursiveScanCost_le`,
  `Papers.arxiv_2411_11049.caterpillar_recursiveScanCost_ge`,
  `Papers.arxiv_2411_11049.not_exists_linear_recursiveScanCost`: sharp
  `O(min(f, |M|) · |M|)` bound and `Ω(|M|²)` counterexample to a uniform `O(|M|)` bound for the
  recursive implementation in Claim 7.
-/

public section

namespace Papers.arxiv_2411_11049

open SimpleGraph

section SizeBound

variable {V : Type*} {T : SimpleGraph V}

private lemma le_two_pow_pred (d : ℕ) (hd : 1 ≤ d) : d ≤ 2 ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hih := ih (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hih
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc
        k + 2 ≤ 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ, mul_two]

/-- Claim 6 (upper bound, `cl:tight-size-bound`, `main.tex:359-367`): for every `f ≥ 1`,
`|FLCA(M, f)| ≤ 2^(f - 1)`. -/
theorem claim_size_bound (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : 1 ≤ f) :
    (algFLCA hT s M hM f).card ≤ 2 ^ (f - 1) := by
  classical
  induction f using Nat.strong_induction_on generalizing M with
  | ind f ih =>
    set ℓ := lca hT s M hM
    set U := activeChildren hT s M ℓ
    by_cases hbase : ℓ ∈ M ∨ f < U.card
    · have hMstar : algFLCA hT s M hM f = {ℓ} := by
        rcases hbase with hℓ | hd
        · exact algFLCA_of_lca_mem hT s hM f hℓ
        · by_cases hℓ : ℓ ∈ M
          · exact algFLCA_of_lca_mem hT s hM f hℓ
          · exact algFLCA_of_lt_card hT s hM f hℓ hd
      rw [hMstar, Finset.card_singleton]
      exact Nat.one_le_two_pow
    · push Not at hbase
      obtain ⟨hℓ, hle⟩ := hbase
      have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
      have hlt : f - U.card + 1 < f := by omega
      have hpos : 1 ≤ f - U.card + 1 := by omega
      rw [card_algFLCA_recurse hT s hM f hℓ hle]
      have hsum :
          ∑ u ∈ U.attach,
              (algFLCA hT s (sectorPart hT s M u.1)
                (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)).card ≤
            U.card * 2 ^ (f - U.card) := by
        calc
          ∑ u ∈ U.attach,
              (algFLCA hT s (sectorPart hT s M u.1)
                (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)).card
            ≤ ∑ _u ∈ U.attach, 2 ^ (f - U.card + 1 - 1) :=
              Finset.sum_le_sum fun u _ ↦
                ih (f - U.card + 1) hlt (((mem_activeChildren_iff hT s).mp u.2).2) hpos
          _ = U.card * 2 ^ (f - U.card) := by
              simp
      have hd_pow : U.card ≤ 2 ^ (U.card - 1) := le_two_pow_pred U.card (by omega)
      calc
        ∑ u ∈ U.attach,
            (algFLCA hT s (sectorPart hT s M u.1)
              (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)).card
          ≤ U.card * 2 ^ (f - U.card) := hsum
        _ ≤ 2 ^ (U.card - 1) * 2 ^ (f - U.card) := Nat.mul_le_mul_right _ hd_pow
        _ = 2 ^ ((U.card - 1) + (f - U.card)) := (pow_add 2 _ _).symm
        _ = 2 ^ (f - 1) := by congr 1; omega

/-- Complete binary tree child characterization: `v` is a child of `u` iff `v.val = b :: u.val`
for some bit `b : Bool`. -/
theorem isChild_completeBinaryTree_iff {h : ℕ} {u v : BinaryTreeVertex h} :
    (isTree_completeBinaryTreeGraph h).IsChild (completeBinaryTreeRoot h) u v ↔
      ∃ b : Bool, v.val = b :: u.val := by
  rw [(isTree_completeBinaryTreeGraph h).isChild_iff_adj_and_dist_eq,
    completeBinaryTreeGraph_adj, dist_completeBinaryTreeRoot, dist_completeBinaryTreeRoot]
  constructor
  · rintro ⟨⟨b, hb⟩ | ⟨b, hb⟩, hdist⟩
    · have hlen := congrArg List.length hb
      simp at hlen
      omega
    · exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨Or.inr ⟨b, hb⟩, ?_⟩
    rw [hb, List.length_cons]

/-- Complete binary tree ancestor characterization: `u` is an ancestor of `v` iff `u.val` is a
suffix of `v.val`. -/
theorem isAncestor_completeBinaryTree_iff {h : ℕ} {u v : BinaryTreeVertex h} :
    (isTree_completeBinaryTreeGraph h).IsAncestor (completeBinaryTreeRoot h) u v ↔
      u.val <:+ v.val := by
  have hT := isTree_completeBinaryTreeGraph h
  set r := completeBinaryTreeRoot h
  suffices ∀ (n : ℕ) (v : BinaryTreeVertex h), v.val.length = n →
      (hT.IsAncestor r u v ↔ u.val <:+ v.val) from this v.val.length v rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hvr : v = r := Subtype.ext ((List.eq_nil_of_length_eq_zero hv).trans
      (completeBinaryTreeRoot_val h).symm)
    subst hvr
    rw [hT.isAncestor_root_iff]
    constructor
    · rintro rfl; exact List.suffix_rfl
    · intro hsuf
      have hlen0 : u.val.length = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [r, completeBinaryTreeRoot_val] using hsuf.length_le)
      exact Subtype.ext ((List.eq_nil_of_length_eq_zero hlen0).trans
        (completeBinaryTreeRoot_val h).symm)
  | succ k ih =>
    intro v hv
    cases hw : v.val with
    | nil => simp [hw] at hv
    | cons b tl =>
      have htl : tl.length = k := by
        simp only [hw, List.length_cons, Nat.add_right_cancel_iff] at hv
        exact hv
      let p : BinaryTreeVertex h := ⟨tl, by have := v.property; omega⟩
      have hchild : hT.IsChild r p v := isChild_completeBinaryTree_iff.mpr ⟨b, hw⟩
      have hne : v ≠ r := hchild.ne_root
      rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hne,
        hT.isAncestor_treeParent_of_isChild hchild, ih p htl]
      constructor
      · rintro (rfl | hsuf)
        · exact hw ▸ List.suffix_rfl
        · exact hsuf.trans ⟨[b], by simp [p]⟩
      · intro hsuf
        rcases hsuf with ⟨pref, hpref⟩
        cases pref with
        | nil =>
          simp only [List.nil_append] at hpref
          exact Or.inl (Subtype.ext (hpref.trans hw.symm))
        | cons b' pref' =>
          rw [List.cons_append] at hpref
          exact Or.inr ⟨pref', (List.cons.inj hpref).2⟩

private lemma algFLCA_congr {hT : T.IsTree} {s : V} {M₁ M₂ : Finset V}
    {h₁ : M₁.Nonempty} {h₂ : M₂.Nonempty} {f₁ f₂ : ℕ} (hM : M₁ = M₂) (hf : f₁ = f₂) :
    algFLCA hT s M₁ h₁ f₁ = algFLCA hT s M₂ h₂ f₂ := by
  subst hM hf
  rfl

private lemma algFLCA_completeBinaryTree_subtree (h : ℕ) :
    ∀ (f : ℕ), 1 ≤ f → ∀ (u : BinaryTreeVertex h), u.val.length + (f - 1) ≤ h →
      ∃ hne : (sectorPart (isTree_completeBinaryTreeGraph h) (completeBinaryTreeRoot h)
        (completeBinaryTreeLeaves h) u).Nonempty,
      algFLCA (isTree_completeBinaryTreeGraph h) (completeBinaryTreeRoot h)
        (sectorPart (isTree_completeBinaryTreeGraph h) (completeBinaryTreeRoot h)
          (completeBinaryTreeLeaves h) u) hne f =
        Finset.univ.filter fun v : BinaryTreeVertex h ↦
          v.val.length = u.val.length + (f - 1) ∧ u.val <:+ v.val := by
  have hT := isTree_completeBinaryTreeGraph h
  set r := completeBinaryTreeRoot h
  intro f
  induction f with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ u hu
    let M_u := sectorPart hT r (completeBinaryTreeLeaves h) u
    let pad : BinaryTreeVertex h :=
      ⟨List.replicate (h - u.val.length) false ++ u.val, by simp; omega⟩
    have hpad_mem : pad ∈ M_u := by
      rw [mem_sectorPart_iff, mem_completeBinaryTreeLeaves, isAncestor_completeBinaryTree_iff]
      refine ⟨by simp [pad]; omega, ⟨List.replicate (h - u.val.length) false, rfl⟩⟩
    have hne : M_u.Nonempty := ⟨pad, hpad_mem⟩
    refine ⟨hne, ?_⟩
    cases k with
    | zero =>
      have hlca : lca hT r M_u hne = u := by
        rw [lca_eq_iff]
        refine ⟨fun v hv ↦ ((mem_sectorPart_iff hT r).mp hv).2, fun w hw ↦ ?_⟩
        by_cases hlen : u.val.length = h
        · have hu_mem : u ∈ M_u := by
            rw [mem_sectorPart_iff, mem_completeBinaryTreeLeaves]
            exact ⟨hlen, hT.isAncestor_refl r u⟩
          exact hw u hu_mem
        · have hlt : u.val.length < h := by have := u.property; omega
          let v₀ : BinaryTreeVertex h :=
            ⟨List.replicate (h - u.val.length) false ++ u.val, by simp; omega⟩
          let v₁ : BinaryTreeVertex h :=
            ⟨List.replicate (h - u.val.length - 1) false ++ (true :: u.val), by simp; omega⟩
          have hv₀ : v₀ ∈ M_u := by
            rw [mem_sectorPart_iff, mem_completeBinaryTreeLeaves, isAncestor_completeBinaryTree_iff]
            exact ⟨by simp [v₀]; omega, ⟨List.replicate (h - u.val.length) false, rfl⟩⟩
          have hv₁ : v₁ ∈ M_u := by
            rw [mem_sectorPart_iff, mem_completeBinaryTreeLeaves, isAncestor_completeBinaryTree_iff]
            exact ⟨by simp [v₁]; omega,
              ⟨List.replicate (h - u.val.length - 1) false ++ [true], by simp [v₁]⟩⟩
          have hw₀ : w.val <:+ v₀.val := isAncestor_completeBinaryTree_iff.mp (hw v₀ hv₀)
          have hw₁ : w.val <:+ v₁.val := isAncestor_completeBinaryTree_iff.mp (hw v₁ hv₁)
          rw [isAncestor_completeBinaryTree_iff]
          by_cases hwl : w.val.length ≤ u.val.length
          · rcases hw₀ with ⟨p, hp⟩
            let q := List.replicate (h - u.val.length) false
            have hq : q ++ u.val = v₀.val := rfl
            have hqp : q.length ≤ p.length := by
              have h1 := congrArg List.length hp
              have h2 := congrArg List.length hq
              simp only [List.length_append] at h1 h2
              omega
            refine ⟨p.drop q.length, ?_⟩
            have hdrop := congrArg (List.drop q.length) (hp.trans hq.symm)
            rwa [List.drop_append_of_le_length hqp, List.drop_left] at hdrop
          · push Not at hwl
            have hpos : 0 < h - u.val.length := by omega
            have hidx0 : h - u.val.length - 1 < v₀.val.length := by
              simp only [v₀, List.length_append, List.length_replicate]; omega
            have hidx1 : h - u.val.length - 1 < v₁.val.length := by
              simp only [v₁, List.length_append, List.length_replicate, List.length_cons]; omega
            have hbit0 : v₀.val[h - u.val.length - 1]'hidx0 = false := by
              simp only [v₀, List.getElem_append_left (by simp; omega : h - u.val.length - 1 <
                (List.replicate (h - u.val.length) false).length), List.getElem_replicate]
            have hbit1 : v₁.val[h - u.val.length - 1]'hidx1 = true := by
              have hlen1 : (List.replicate (h - u.val.length - 1) false).length =
                  h - u.val.length - 1 := by simp
              simp only [v₁]
              rw [List.getElem_append_right (by omega)]
              simp [hlen1]
            rcases hw₀ with ⟨p₀, hp₀⟩
            rcases hw₁ with ⟨p₁, hp₁⟩
            have hp₀_len : p₀.length = h - w.val.length := by
              have := congrArg List.length hp₀; simp [v₀] at this; omega
            have hp₁_len : p₁.length = h - w.val.length := by
              have := congrArg List.length hp₁; simp [v₁] at this; omega
            have idx_ge : p₀.length ≤ h - u.val.length - 1 := by omega
            have idx_ge1 : p₁.length ≤ h - u.val.length - 1 := by omega
            have h0eq : v₀.val[h - u.val.length - 1]'hidx0 =
                w.val[h - u.val.length - 1 - p₀.length]'(by omega) := by
              have h1 := List.getElem_append_right (as := p₀) (bs := w.val) idx_ge
                (h₂ := by rw [hp₀]; exact hidx0)
              simpa [hp₀] using h1
            have h1eq : v₁.val[h - u.val.length - 1]'hidx1 =
                w.val[h - u.val.length - 1 - p₁.length]'(by omega) := by
              have h1 := List.getElem_append_right (as := p₁) (bs := w.val) idx_ge1
                (h₂ := by rw [hp₁]; exact hidx1)
              simpa [hp₁] using h1
            have hsame : h - u.val.length - 1 - p₀.length = h - u.val.length - 1 - p₁.length := by
              omega
            rw [hbit0] at h0eq
            rw [hbit1] at h1eq
            have h0eq' : false = w.val[h - u.val.length - 1 - p₁.length]'(by omega) := by
              simpa only [hsame] using h0eq
            exact (Bool.false_ne_true (h0eq'.trans h1eq.symm)).elim
      rw [algFLCA_one, hlca]
      ext v
      simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.add_sub_cancel, Nat.add_zero]
      constructor
      · rintro rfl; exact ⟨rfl, List.suffix_rfl⟩
      · rintro ⟨hlen, hsuf⟩
        rcases hsuf with ⟨pref, hpref⟩
        have hnil : pref = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hpref; simp at this; omega)
        subst hnil
        exact Subtype.ext hpref.symm
    | succ m =>
      have hlt : u.val.length < h := by omega
      let c₀ : BinaryTreeVertex h := ⟨false :: u.val, by simp; omega⟩
      let c₁ : BinaryTreeVertex h := ⟨true :: u.val, by simp; omega⟩
      have hc₀_child : hT.IsChild r u c₀ := isChild_completeBinaryTree_iff.mpr ⟨false, rfl⟩
      have hc₁_child : hT.IsChild r u c₁ := isChild_completeBinaryTree_iff.mpr ⟨true, rfl⟩
      have hc₀_ne_c₁ : c₀ ≠ c₁ := by
        intro heq
        have := congrArg Subtype.val heq
        simp [c₀, c₁] at this
      have hM_c₀ : sectorPart hT r M_u c₀ = sectorPart hT r (completeBinaryTreeLeaves h) c₀ := by
        ext v
        simp only [M_u, mem_sectorPart_iff]
        exact ⟨fun ⟨⟨hvL, _⟩, hv0⟩ ↦ ⟨hvL, hv0⟩,
          fun ⟨hvL, hv0⟩ ↦ ⟨⟨hvL, hT.isAncestor_trans hc₀_child.isAncestor hv0⟩, hv0⟩⟩
      have hM_c₁ : sectorPart hT r M_u c₁ = sectorPart hT r (completeBinaryTreeLeaves h) c₁ := by
        ext v
        simp only [M_u, mem_sectorPart_iff]
        exact ⟨fun ⟨⟨hvL, _⟩, hv1⟩ ↦ ⟨hvL, hv1⟩,
          fun ⟨hvL, hv1⟩ ↦ ⟨⟨hvL, hT.isAncestor_trans hc₁_child.isAncestor hv1⟩, hv1⟩⟩
      obtain ⟨hne₀, hih₀⟩ := ih (Nat.succ_pos m) c₀ (by simp [c₀]; omega)
      obtain ⟨hne₁, hih₁⟩ := ih (Nat.succ_pos m) c₁ (by simp [c₁]; omega)
      have hlca : lca hT r M_u hne = u := by
        rw [lca_eq_iff]
        refine ⟨fun v hv ↦ ((mem_sectorPart_iff hT r).mp hv).2, fun w hw ↦ ?_⟩
        obtain ⟨v₀, hv₀⟩ := hne₀
        obtain ⟨v₁, hv₁⟩ := hne₁
        have hv₀' : v₀ ∈ M_u := by rw [← hM_c₀] at hv₀; exact sectorPart_subset hT r M_u c₀ hv₀
        have hv₁' : v₁ ∈ M_u := by rw [← hM_c₁] at hv₁; exact sectorPart_subset hT r M_u c₁ hv₁
        have hw₀ := hw v₀ hv₀'
        have hw₁ := hw v₁ hv₁'
        have hc₀v₀ := ((mem_sectorPart_iff hT r).mp hv₀).2
        have hc₁v₁ := ((mem_sectorPart_iff hT r).mp hv₁).2
        rcases isAncestor_total_of_isAncestor hT hw₀ hc₀v₀ with hwc₀ | hc₀w
        · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₀_child.ne_root).mp hwc₀ with
            rfl | hwpar
          · exfalso
            exact Set.disjoint_left.mp
              (hT.disjoint_sector_of_isChild_ne hc₀_child hc₁_child hc₀_ne_c₁)
              ((hT.mem_sector_iff (o := r)).mpr hw₁) ((hT.mem_sector_iff (o := r)).mpr hc₁v₁)
          · rwa [hT.isAncestor_treeParent_of_isChild hc₀_child] at hwpar
        · exfalso
          exact Set.disjoint_left.mp
            (hT.disjoint_sector_of_isChild_ne hc₀_child hc₁_child hc₀_ne_c₁)
            ((hT.mem_sector_iff (o := r)).mpr (hT.isAncestor_trans hc₀w hw₁))
            ((hT.mem_sector_iff (o := r)).mpr hc₁v₁)
      have hu_not_mem : lca hT r M_u hne ∉ M_u := by
        rw [hlca, mem_sectorPart_iff, mem_completeBinaryTreeLeaves]
        intro ⟨hlen, _⟩
        omega
      have hU_eq : activeChildren hT r M_u (lca hT r M_u hne) = {c₀, c₁} := by
        rw [hlca]
        ext c
        rw [mem_activeChildren_iff, Finset.mem_insert, Finset.mem_singleton,
          isChild_completeBinaryTree_iff]
        constructor
        · rintro ⟨⟨b, hb⟩, _⟩
          cases b
          · exact Or.inl (Subtype.ext hb)
          · exact Or.inr (Subtype.ext hb)
        · rintro (rfl | rfl)
          · exact ⟨⟨false, rfl⟩, by rw [hM_c₀]; exact hne₀⟩
          · exact ⟨⟨true, rfl⟩, by rw [hM_c₁]; exact hne₁⟩
      have hU_card : (activeChildren hT r M_u (lca hT r M_u hne)).card = 2 := by
        rw [hU_eq, Finset.card_pair hc₀_ne_c₁]
      have hle_f : (activeChildren hT r M_u (lca hT r M_u hne)).card ≤ m + 2 := by omega
      rw [algFLCA_recurse hT r hne (m + 2) hu_not_mem hle_f]
      have hparam : m + 2 - (activeChildren hT r M_u (lca hT r M_u hne)).card + 1 = m + 1 := by
        omega
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨c, hcU, hvc⟩
        rw [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hcU
        rcases hcU with rfl | rfl
        · have hvc' : v ∈ algFLCA hT r (sectorPart hT r (completeBinaryTreeLeaves h) c₀)
              hne₀ (m + 1) := by
            rwa [algFLCA_congr hM_c₀ hparam] at hvc
          rw [hih₀, Finset.mem_filter] at hvc'
          obtain ⟨-, hlen, hsuf⟩ := hvc'
          refine ⟨by simp [c₀] at hlen; omega,
            List.IsSuffix.trans (⟨[false], rfl⟩ : u.val <:+ c₀.val) hsuf⟩
        · have hvc' : v ∈ algFLCA hT r (sectorPart hT r (completeBinaryTreeLeaves h) c₁)
              hne₁ (m + 1) := by
            rwa [algFLCA_congr hM_c₁ hparam] at hvc
          rw [hih₁, Finset.mem_filter] at hvc'
          obtain ⟨-, hlen, hsuf⟩ := hvc'
          refine ⟨by simp [c₁] at hlen; omega,
            List.IsSuffix.trans (⟨[true], rfl⟩ : u.val <:+ c₁.val) hsuf⟩
      · rintro ⟨hlen, pref, hpref⟩
        rcases List.eq_nil_or_concat pref with rfl | ⟨pref', b, rfl⟩
        · rw [List.nil_append] at hpref
          have := congrArg List.length hpref
          omega
        · cases b
          · refine ⟨c₀, by rw [hU_eq]; simp, ?_⟩
            have hmem₀ : v ∈ algFLCA hT r (sectorPart hT r (completeBinaryTreeLeaves h) c₀)
                hne₀ (m + 1) := by
              rw [hih₀, Finset.mem_filter]
              refine ⟨Finset.mem_univ v, by simp [c₀]; omega,
                ⟨pref', by simpa [c₀] using hpref⟩⟩
            rwa [algFLCA_congr hM_c₀.symm hparam.symm] at hmem₀
          · refine ⟨c₁, by rw [hU_eq]; simp, ?_⟩
            have hmem₁ : v ∈ algFLCA hT r (sectorPart hT r (completeBinaryTreeLeaves h) c₁)
                hne₁ (m + 1) := by
              rw [hih₁, Finset.mem_filter]
              refine ⟨Finset.mem_univ v, by simp [c₁]; omega,
                ⟨pref', by simpa [c₁] using hpref⟩⟩
            rwa [algFLCA_congr hM_c₁.symm hparam.symm] at hmem₁

/-- In the complete binary tree of height `h ≥ f - 1` with all leaves marked, `FLCA(M, f)` is
the exact set of all vertices at depth `f - 1` (`main.tex:368-369`). -/
theorem algFLCA_completeBinaryTreeLeaves {h f : ℕ} (hf : 1 ≤ f) (hfh : f - 1 ≤ h) :
    ∃ hM : (completeBinaryTreeLeaves h).Nonempty,
      algFLCA (isTree_completeBinaryTreeGraph h) (completeBinaryTreeRoot h)
        (completeBinaryTreeLeaves h) hM f =
        Finset.univ.filter fun v : BinaryTreeVertex h ↦ v.val.length = f - 1 := by
  have hsec : sectorPart (isTree_completeBinaryTreeGraph h) (completeBinaryTreeRoot h)
      (completeBinaryTreeLeaves h) (completeBinaryTreeRoot h) = completeBinaryTreeLeaves h := by
    ext v
    simp [mem_sectorPart_iff]
  obtain ⟨hne, heq⟩ := algFLCA_completeBinaryTree_subtree h f hf (completeBinaryTreeRoot h)
    (by simpa [completeBinaryTreeRoot_val] using hfh)
  have hM : (completeBinaryTreeLeaves h).Nonempty := hsec ▸ hne
  refine ⟨hM, ?_⟩
  have h1 : algFLCA (isTree_completeBinaryTreeGraph h) (completeBinaryTreeRoot h)
      (completeBinaryTreeLeaves h) hM f =
      Finset.univ.filter fun v : BinaryTreeVertex h ↦
        v.val.length = (completeBinaryTreeRoot h).val.length + (f - 1) ∧
          (completeBinaryTreeRoot h).val <:+ v.val := by
    rw [algFLCA_congr hsec.symm rfl]
    exact heq
  rw [h1]
  ext v
  simp [completeBinaryTreeRoot_val]

private def binaryTreeDepthEquiv {h d : ℕ} (hd : d ≤ h) :
    {v : BinaryTreeVertex h // v.val.length = d} ≃ (Fin d → Bool) where
  toFun v i := v.1.val[i.val]'(v.2.symm ▸ i.isLt)
  invFun g := ⟨⟨List.ofFn g, by simp [hd]⟩, by simp⟩
  left_inv v := by
    refine Subtype.ext (Subtype.ext ?_)
    apply List.ext_getElem
    · simp [v.property]
    · intro i _ _
      simp
  right_inv g := by
    ext i
    simp

/-- The complete binary tree of height `h ≥ f - 1` with all leaves marked satisfies
`|FLCA(M, f)| = 2^(f - 1)` (`main.tex:368-370`). -/
theorem card_algFLCA_completeBinaryTreeLeaves {h f : ℕ} (hf : 1 ≤ f) (hfh : f - 1 ≤ h) :
    ∃ hM : (completeBinaryTreeLeaves h).Nonempty,
      (algFLCA (isTree_completeBinaryTreeGraph h) (completeBinaryTreeRoot h)
        (completeBinaryTreeLeaves h) hM f).card = 2 ^ (f - 1) := by
  obtain ⟨hM, heq⟩ := algFLCA_completeBinaryTreeLeaves hf hfh
  refine ⟨hM, ?_⟩
  rw [heq, ← Fintype.card_subtype, Fintype.card_congr (binaryTreeDepthEquiv hfh)]
  simp

/-- Claim 6 (tightness, `cl:tight-size-bound`, `main.tex:360`) & Theorem 1(2) (`thm:FLCA`
part 2, `main.tex:193-194`): for every `f ≥ 1`, there exist a finite rooted tree `(T, s)` and a
nonempty marked set `M` with `|FLCA(M, f)| = 2^(f - 1)`. -/
theorem claim_size_bound_tight {f : ℕ} (hf : 1 ≤ f) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V) (hT : T.IsTree) (s : V)
      (M : Finset V) (hM : M.Nonempty),
      (algFLCA hT s M hM f).card = 2 ^ (f - 1) := by
  obtain ⟨hM, hcard⟩ := card_algFLCA_completeBinaryTreeLeaves (h := f - 1) hf le_rfl
  exact ⟨BinaryTreeVertex (f - 1), inferInstance, completeBinaryTreeGraph (f - 1),
    isTree_completeBinaryTreeGraph (f - 1), completeBinaryTreeRoot (f - 1),
    completeBinaryTreeLeaves (f - 1), hM, hcard⟩

end SizeBound

section EdgeFaults

variable {V : Type*} {T : SimpleGraph V}

/-- Reachability from `u` to `v` in `T - (FV ∪ FE)`, avoiding both failed vertices `FV` and
failed edges `FE`. -/
def ReachableAvoidingMixed (T : SimpleGraph V) (FV : Finset V) (FE : Finset (Sym2 V))
    (u v : V) : Prop :=
  ∃ w : T.Walk u v, (∀ x ∈ w.support, x ∉ FV) ∧ (∀ e ∈ w.edges, e ∉ FE)

/-- Mixed vertex-and-edge covering: failing `FV ⊆ V(T)` and `FE ⊆ E(T)` disconnects the root `s`
from every vertex of `M`. -/
@[expose] def CoversMixed (T : SimpleGraph V) (s : V) (FV : Finset V) (FE : Finset (Sym2 V))
    (M : Finset V) : Prop :=
  ∀ v ∈ M, ¬ ReachableAvoidingMixed T FV FE s v

/-- Mixed `f`-fault equivalence (`main.tex:201-205`): for every mixed fault set
`FV ⊆ V(T)`, `FE ⊆ E(T)` with `|FV| + |FE| ≤ f`, `s` stays connected to `M` in `T - (FV ∪ FE)`
iff `s` stays connected to `N`. -/
@[expose] def MixedFaultEquiv (T : SimpleGraph V) (s : V) (f : ℕ) (M N : Finset V) : Prop :=
  ∀ (FV : Finset V) (FE : Finset (Sym2 V)),
    (∀ e ∈ FE, e ∈ T.edgeSet) → FV.card + FE.card ≤ f →
    (CoversMixed T s FV FE M ↔ CoversMixed T s FV FE N)

/-- The lower (child) endpoint of an edge `e` in a rooted tree `(T, s)` (`main.tex:205`). -/
noncomputable def lowerEndpoint (hT : T.IsTree) (s : V) (e : Sym2 V) : V := by
  classical
  exact if h : ∃ u v : V, e = s(u, v) ∧ hT.IsChild s u v then h.choose_spec.choose else s

/-- For any child edge `s(u, v)` with `IsChild s u v`, `lowerEndpoint` equals `v`. -/
theorem lowerEndpoint_eq_of_isChild (hT : T.IsTree) {s u v : V} (huv : hT.IsChild s u v) :
    lowerEndpoint hT s s(u, v) = v := by
  classical
  unfold lowerEndpoint
  split_ifs with hex
  · have hspec := hex.choose_spec.choose_spec
    rcases Sym2.eq_iff.mp hspec.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2.symm
    · exfalso
      have h1' := huv.vertexLength_eq
      have h2' := hspec.2.vertexLength_eq
      rw [← h1, ← h2] at h2'
      omega
  · exact absurd ⟨u, v, rfl, huv⟩ hex

/-- Every edge `e ∈ T.edgeSet` has `e = s(treeParent s (lowerEndpoint e), lowerEndpoint e)` with
`lowerEndpoint e ≠ s`. -/
theorem lowerEndpoint_spec (hT : T.IsTree) (s : V) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    ∃ u : V, e = s(u, lowerEndpoint hT s e) ∧ hT.IsChild s u (lowerEndpoint hT s e) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : T.Adj a b := he
    rcases (hT.adj_iff_isChild_or_isChild (o := s)).mp hadj with hab | hba
    · exact ⟨a, by rw [lowerEndpoint_eq_of_isChild hT hab], by
        rwa [lowerEndpoint_eq_of_isChild hT hab]⟩
    · exact ⟨b, by rw [Sym2.eq_swap, lowerEndpoint_eq_of_isChild hT hba], by
        rw [Sym2.eq_swap]; rwa [lowerEndpoint_eq_of_isChild hT hba]⟩

/-- An edge `e ∈ T.edgeSet` lies on the unique root-to-`v` path iff its lower endpoint is an
ancestor of `v` (`main.tex:205`). -/
theorem mem_uniquePath_edges_iff_isAncestor_lowerEndpoint (hT : T.IsTree) (s : V)
    {e : Sym2 V} (he : e ∈ T.edgeSet) (v : V) :
    e ∈ (hT.uniquePath s v).edges ↔ hT.IsAncestor s (lowerEndpoint hT s e) v := by
  obtain ⟨u, heq, huv⟩ := lowerEndpoint_spec hT s he
  set w := lowerEndpoint hT s e
  rw [heq]
  constructor
  · intro hedge
    have hw_supp : w ∈ (hT.uniquePath s v).support :=
      Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap] at hedge)
    exact (hT.isAncestor_def s w v).mpr hw_supp
  · intro hwv
    have hsplit : (hT.uniquePath s w).append (hT.uniquePath w v) = hT.uniquePath s v :=
      hT.uniquePath_append_of_mem_support ((hT.isAncestor_def s w v).mp hwv)
    rw [← hsplit, Walk.edges_append, List.mem_append]
    left
    have hpath_w : (hT.uniquePath s u).append (Walk.cons huv.adj Walk.nil) =
        hT.uniquePath s w := by
      apply hT.uniquePath_eq_of_isPath
      have hw_not_u : w ∉ (hT.uniquePath s u).support := by
        intro hw_mem
        exact hT.notMem_sector_of_isChild huv
          ((hT.mem_sector_iff (o := s)).mpr ((hT.isAncestor_def s w u).mpr hw_mem))
      let hrev := ((hT.uniquePath s u).reverse.cons huv.adj.symm)
      have hrev_path : hrev.IsPath :=
        Walk.IsPath.cons (hT.uniquePath_isPath s u).reverse (by
          rwa [Walk.support_reverse, List.mem_reverse])
      have heq_rev : hrev.reverse = (hT.uniquePath s u).append (Walk.cons huv.adj Walk.nil) := by
        simp [hrev]
      rw [← heq_rev]
      exact hrev_path.reverse
    rw [← hpath_w, Walk.edges_append, List.mem_append]
    right
    simp

/-- Replacing each failed edge by its lower endpoint leaves root-to-`M` disconnection invariant
(`main.tex:205`). -/
theorem coversMixed_iff_covers_lowerEndpoints [DecidableEq V] (hT : T.IsTree) (s : V)
    (FV : Finset V) (FE : Finset (Sym2 V)) (hFE : ∀ e ∈ FE, e ∈ T.edgeSet) (M : Finset V) :
    CoversMixed T s FV FE M ↔ Covers hT s (FV ∪ FE.image (lowerEndpoint hT s)) M := by
  constructor
  · intro hmix v hv
    by_contra hnot
    push Not at hnot
    apply hmix v hv
    refine ⟨hT.uniquePath s v, fun x hx hxFV ↦ ?_, fun e he heFE ↦ ?_⟩
    · exact hnot x (Finset.mem_union_left _ hxFV) ((hT.isAncestor_def s x v).mpr hx)
    · have hanc := (mem_uniquePath_edges_iff_isAncestor_lowerEndpoint hT s (hFE e heFE) v).mp he
      exact hnot (lowerEndpoint hT s e)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heFE)) hanc
  · rintro hcov v hv ⟨w, hwV, hwE⟩
    obtain ⟨a, haU, hav⟩ := hcov v hv
    have hp : w.toPath.1 = hT.uniquePath s v := hT.uniquePath_eq_of_isPath w.toPath.2
    rcases Finset.mem_union.mp haU with haFV | haImg
    · have haPath : a ∈ w.toPath.1.support := by rwa [hp, ← hT.isAncestor_def]
      exact hwV a (Walk.support_toPath_subset_support w haPath) haFV
    · obtain ⟨e, heFE, rfl⟩ := Finset.mem_image.mp haImg
      have hePath : e ∈ w.toPath.1.edges := by
        rw [hp]
        exact (mem_uniquePath_edges_iff_isAncestor_lowerEndpoint hT s (hFE e heFE) v).mpr hav
      exact hwE e (Walk.edges_toPath_subset_edges w hePath) heFE

/-- Edge Faults equivalence (`main.tex:201-205`): mixed vertex-and-edge `f`-fault equivalence is
identical to vertex-only `f`-fault equivalence. -/
theorem mixedFaultEquiv_iff_faultEquiv (hT : T.IsTree) (s : V) (f : ℕ) (M N : Finset V) :
    MixedFaultEquiv T s f M N ↔ FaultEquiv hT s f M N := by
  classical
  constructor
  · intro hmix F hF
    have h := hmix F ∅ (by simp) (by simpa using hF)
    rw [coversMixed_iff_covers_lowerEndpoints hT s F ∅ (by simp) M,
      coversMixed_iff_covers_lowerEndpoints hT s F ∅ (by simp) N] at h
    simpa using h
  · intro hfeq FV FE hFE hcard
    rw [coversMixed_iff_covers_lowerEndpoints hT s FV FE hFE M,
      coversMixed_iff_covers_lowerEndpoints hT s FV FE hFE N]
    have hcard' : (FV ∪ FE.image (lowerEndpoint hT s)).card ≤ f := by
      calc
        (FV ∪ FE.image (lowerEndpoint hT s)).card
          ≤ FV.card + (FE.image (lowerEndpoint hT s)).card := Finset.card_union_le _ _
        _ ≤ FV.card + FE.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ f := hcard
    exact hfeq _ hcard'

/-- Edge Faults unique minimality (`main.tex:203-204`): `FLCA(M, f)` is the unique minimal-size
vertex set equivalent to `M` under at most `f` mixed vertex and edge failures. -/
theorem theorem_edge_faults_unique_minimal (hT : T.IsTree) (s : V) {M : Finset V}
    (hM : M.Nonempty) {f : ℕ} (hf : 1 ≤ f) :
    ∃! Mstar : Finset V,
      MixedFaultEquiv T s f Mstar M ∧
      ∀ N : Finset V, MixedFaultEquiv T s f N M → Mstar.card ≤ N.card := by
  have huniq := theorem_flca_exists_unique hT s hM hf
  simpa only [isOptimalFLCA_iff, mixedFaultEquiv_iff_faultEquiv hT s f] using huniq

end EdgeFaults

section Aggregation

variable {V : Type*} {T : SimpleGraph V}

/-- Aggregation property (`main.tex:209`): `FLCA(A ∪ B, f) = FLCA(A ∪ FLCA(B, f), f)`. -/
theorem algFLCA_aggregation_right [DecidableEq V] (hT : T.IsTree) (s : V)
    (A : Finset V) {B : Finset V} (hB : B.Nonempty) {f : ℕ} (hf : 1 ≤ f) :
    algFLCA hT s (A ∪ B) (hB.mono Finset.subset_union_right) f =
      algFLCA hT s (A ∪ algFLCA hT s B hB f)
        ((algFLCA_nonempty hT s hB f).mono Finset.subset_union_right) f := by
  have heq : FaultEquiv hT s f (A ∪ B) (A ∪ algFLCA hT s B hB f) :=
    (FaultEquiv.refl hT s f A).union_congr (claim_fault_equivalent hT s hB hf).symm
  exact algFLCA_eq_of_faultEquiv hT s _ _ hf heq

/-- Symmetric aggregation property: `FLCA(A ∪ B, f) = FLCA(FLCA(A, f) ∪ B, f)`. -/
theorem algFLCA_aggregation_left [DecidableEq V] (hT : T.IsTree) (s : V)
    {A : Finset V} (hA : A.Nonempty) (B : Finset V) {f : ℕ} (hf : 1 ≤ f) :
    algFLCA hT s (A ∪ B) (hA.mono Finset.subset_union_left) f =
      algFLCA hT s (algFLCA hT s A hA f ∪ B)
        ((algFLCA_nonempty hT s hA f).mono Finset.subset_union_left) f := by
  have heq : FaultEquiv hT s f (A ∪ B) (algFLCA hT s A hA f ∪ B) :=
    (claim_fault_equivalent hT s hA hf).symm.union_congr (FaultEquiv.refl hT s f B)
  exact algFLCA_eq_of_faultEquiv hT s _ _ hf heq

/-- Streaming batch update (`main.tex:211-213`): maintaining `M*_t = FLCA(M₁ ∪ … ∪ M_t, f)`
updates upon arrival of `M_{t+1}` via `M*_{t+1} = FLCA(M*_t ∪ M_{t+1}, f)`. -/
theorem algFLCA_batch_step [DecidableEq V] (hT : T.IsTree) (s : V)
    {prev next : Finset V} (hprev : prev.Nonempty) {f : ℕ} (hf : 1 ≤ f) :
    algFLCA hT s (prev ∪ next) (hprev.mono Finset.subset_union_left) f =
      algFLCA hT s (algFLCA hT s prev hprev f ∪ next)
        ((algFLCA_nonempty hT s hprev f).mono Finset.subset_union_left) f :=
  algFLCA_aggregation_left hT s hprev next hf

end Aggregation

section RecursiveScanCostAnalysis

variable {V : Type*} {T : SimpleGraph V}

/-- Total number of marked-vertex inspections performed across all recursive invocations of
Algorithm `A` (`alg:FLCA`, `main.tex:226-242` & Claim 7, `main.tex:400-418`): each invocation on
`(M, f)` scans `|M|` vertices (to compute `LCA(M)` and, when recursing, partition `M`), and then
recurses on `(M_i, f - d + 1)`. -/
noncomputable def recursiveScanCost (hT : T.IsTree) (s : V) (M : Finset V) (hM : M.Nonempty) :
    ℕ → ℕ
  | f => by
    classical
    exact
      let ℓ := lca hT s M hM
      if hℓ : ℓ ∈ M then M.card
      else
        let U := activeChildren hT s M ℓ
        if hd : f < U.card then M.card
        else
          M.card + ∑ u ∈ U.attach,
            have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
            have hf_lt : f - U.card + 1 < f := by omega
            have hne : (sectorPart hT s M u.1).Nonempty :=
              ((mem_activeChildren_iff hT s).mp u.2).2
            recursiveScanCost hT s (sectorPart hT s M u.1) hne (f - U.card + 1)
termination_by f => f

private lemma recursiveScanCost_congr {hT : T.IsTree} {s : V} {M₁ M₂ : Finset V}
    {h₁ : M₁.Nonempty} {h₂ : M₂.Nonempty} {f₁ f₂ : ℕ} (hM : M₁ = M₂) (hf : f₁ = f₂) :
    recursiveScanCost hT s M₁ h₁ f₁ = recursiveScanCost hT s M₂ h₂ f₂ := by
  subst hM hf
  rfl

/-- Base case 1 of `recursiveScanCost`: if `LCA(M) ∈ M`, the cost is `|M|`. -/
theorem recursiveScanCost_of_lca_mem (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    (f : ℕ) (hℓ : lca hT s M hM ∈ M) :
    recursiveScanCost hT s M hM f = M.card := by
  rw [recursiveScanCost]
  simp [hℓ]

/-- Base case 2 of `recursiveScanCost`: if `LCA(M) ∉ M` and `d > f`, the cost is `|M|`. -/
theorem recursiveScanCost_of_lt_card (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    (f : ℕ) (hℓ : lca hT s M hM ∉ M)
    (hd : f < (activeChildren hT s M (lca hT s M hM)).card) :
    recursiveScanCost hT s M hM f = M.card := by
  rw [recursiveScanCost]
  simp [hℓ, hd]

/-- Recursive equation of `recursiveScanCost`. -/
theorem recursiveScanCost_recurse (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    (f : ℕ) (hℓ : lca hT s M hM ∉ M)
    (hd : (activeChildren hT s M (lca hT s M hM)).card ≤ f) :
    recursiveScanCost hT s M hM f =
      M.card + ∑ u ∈ (activeChildren hT s M (lca hT s M hM)).attach,
        recursiveScanCost hT s (sectorPart hT s M u.1)
          (((mem_activeChildren_iff hT s).mp u.2).2)
          (f - (activeChildren hT s M (lca hT s M hM)).card + 1) := by
  rw [recursiveScanCost]
  have hnot : ¬ f < (activeChildren hT s M (lca hT s M hM)).card := not_lt.mpr hd
  simp only [hℓ, ↓reduceDIte, hnot]

/-- Sharp upper bound for Claim 7's recursive implementation (`main.tex:400-418`):
`recursiveScanCost ≤ min(f, |M|) · |M| ≤ f · |M|`. In particular, it is `O(|M|)` for every fixed
fault parameter `f`. -/
theorem recursiveScanCost_le (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : 1 ≤ f) :
    recursiveScanCost hT s M hM f ≤ min f M.card * M.card := by
  classical
  induction f using Nat.strong_induction_on generalizing M with
  | ind f ih =>
    set ℓ := lca hT s M hM
    set U := activeChildren hT s M ℓ
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr hM
    have hmin_pos : 1 ≤ min f M.card := le_min hf hMpos
    by_cases hbase : ℓ ∈ M ∨ f < U.card
    · have hcost : recursiveScanCost hT s M hM f = M.card := by
        rcases hbase with hℓ | hd
        · exact recursiveScanCost_of_lca_mem hT s hM f hℓ
        · by_cases hℓ : ℓ ∈ M
          · exact recursiveScanCost_of_lca_mem hT s hM f hℓ
          · exact recursiveScanCost_of_lt_card hT s hM f hℓ hd
      rw [hcost]
      exact Nat.le_mul_of_pos_left M.card hmin_pos
    · push Not at hbase
      obtain ⟨hℓ, hle⟩ := hbase
      have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
      have hlt : f - U.card + 1 < f := by omega
      have hpos : 1 ≤ f - U.card + 1 := by omega
      rw [recursiveScanCost_recurse hT s hM f hℓ hle]
      have hdisj : Set.PairwiseDisjoint (U : Set V) (fun u ↦ sectorPart hT s M u) := by
        intro u₁ hu₁ u₂ hu₂ hne
        exact disjoint_sectorPart_of_isChild_ne hT
          ((mem_activeChildren_iff hT s).mp hu₁).1
          ((mem_activeChildren_iff hT s).mp hu₂).1 hne M
      have hsum_card : ∑ u ∈ U.attach, (sectorPart hT s M u.1).card = M.card := by
        rw [Finset.sum_attach U (fun u ↦ (sectorPart hT s M u).card), ← Finset.card_biUnion hdisj,
          biUnion_sectorPart_activeChildren hT s hM hℓ]
      have hsum_le :
          ∑ u ∈ U.attach,
              recursiveScanCost hT s (sectorPart hT s M u.1)
                (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1) ≤
            (min f M.card - 1) * M.card := by
        calc
          ∑ u ∈ U.attach,
              recursiveScanCost hT s (sectorPart hT s M u.1)
                (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)
            ≤ ∑ u ∈ U.attach,
                min (f - U.card + 1) (sectorPart hT s M u.1).card *
                  (sectorPart hT s M u.1).card :=
              Finset.sum_le_sum fun u _ ↦
                ih (f - U.card + 1) hlt (((mem_activeChildren_iff hT s).mp u.2).2) hpos
          _ ≤ ∑ u ∈ U.attach, (min f M.card - 1) * (sectorPart hT s M u.1).card := by
              refine Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ ?_
              have hltM := card_sectorPart_lt_of_mem_activeChildren hT s hM hℓ u.2
              omega
          _ = (min f M.card - 1) * ∑ u ∈ U.attach, (sectorPart hT s M u.1).card :=
              (Finset.mul_sum _ _ _).symm
          _ = (min f M.card - 1) * M.card := by rw [hsum_card]
      calc
        M.card + ∑ u ∈ U.attach,
            recursiveScanCost hT s (sectorPart hT s M u.1)
              (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)
          ≤ M.card + (min f M.card - 1) * M.card := Nat.add_le_add_left hsum_le _
        _ = (1 + (min f M.card - 1)) * M.card := by rw [add_mul, one_mul]
        _ = min f M.card * M.card := by congr 1; omega

/-- Corollary: `recursiveScanCost ≤ f · |M|`. -/
theorem recursiveScanCost_le_mul (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : 1 ≤ f) :
    recursiveScanCost hT s M hM f ≤ f * M.card :=
  (recursiveScanCost_le hT s hM hf).trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))

/-- The `2m`-vertex caterpillar graph on `Fin m × Bool`: spine vertices `(i, false)` form a path
`0 - 1 - … - (m - 1)` and each spine vertex `(i, false)` has an attached leaf `(i, true)`. -/
def caterpillarGraph (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj u v :=
    (u.2 = false ∧ v.2 = false ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
    (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, Or.inr h3⟩
    · exact Or.inl ⟨h2, h1, Or.inl h3⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨-, -, h3 | h3⟩ | ⟨-, h2⟩
    · omega
    · omega
    · exact h2 rfl⟩

/-- Root `(0, false)` of `caterpillarGraph m` (for `m > 0`). -/
def caterpillarRoot (m : ℕ) (hm : 0 < m) : Fin m × Bool :=
  (⟨0, hm⟩, false)

/-- The `m` leaves `{(i, true) | i : Fin m}` of `caterpillarGraph m`. -/
def caterpillarLeaves (m : ℕ) : Finset (Fin m × Bool) :=
  Finset.univ.image fun i : Fin m ↦ (i, true)

/-- Cardinality of `caterpillarLeaves m` is `m`. -/
theorem card_caterpillarLeaves (m : ℕ) : (caterpillarLeaves m).card = m := by
  rw [caterpillarLeaves, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact congrArg Prod.fst hij

private def spineWalkUp (m : ℕ) (hm : 0 < m) :
    ∀ (k : ℕ) (hk : k < m),
      (caterpillarGraph m).Walk (caterpillarRoot m hm) (⟨k, hk⟩, false)
  | 0, _ => Walk.nil
  | k + 1, hk =>
    (spineWalkUp m hm k (Nat.lt_of_succ_lt hk)).append
      (Walk.cons (Or.inl ⟨rfl, rfl, Or.inl rfl⟩) Walk.nil)

private lemma spineWalkUp_length (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : k < m) :
    (spineWalkUp m hm k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [spineWalkUp, ih (Nat.lt_of_succ_lt hk)]
    rfl

private def walkFromCaterpillarRoot (m : ℕ) (hm : 0 < m) (v : Fin m × Bool) :
    (caterpillarGraph m).Walk (caterpillarRoot m hm) v :=
  match v with
  | (i, false) => spineWalkUp m hm i.val i.isLt
  | (i, true) =>
    have hadj : (caterpillarGraph m).Adj (⟨i.val, i.isLt⟩, false) (i, true) :=
      Or.inr ⟨rfl, Bool.false_ne_true⟩
    (spineWalkUp m hm i.val i.isLt).append (Walk.cons hadj Walk.nil)

private lemma walkFromCaterpillarRoot_length (m : ℕ) (hm : 0 < m) (v : Fin m × Bool) :
    (walkFromCaterpillarRoot m hm v).length = v.1.val + if v.2 then 1 else 0 := by
  rcases v with ⟨i, b⟩
  cases b
  · simpa [walkFromCaterpillarRoot] using spineWalkUp_length m hm i.val i.isLt
  · simp [walkFromCaterpillarRoot, spineWalkUp_length]
    rfl

private lemma caterpillar_depth_step {m : ℕ} {u v : Fin m × Bool}
    (hadj : (caterpillarGraph m).Adj u v) :
    (v.1.val + if v.2 then 1 else 0) ≤ (u.1.val + if u.2 then 1 else 0) + 1 := by
  rcases hadj with ⟨hu, hv, h | h⟩ | ⟨h1, h2⟩
  · simp [hu, hv]; omega
  · simp [hu, hv]; omega
  · cases hu : u.2 <;> cases hv : v.2 <;> simp_all
    omega

/-- `caterpillarGraph m` is a tree for every `m > 0`. -/
theorem isTree_caterpillarGraph (m : ℕ) (hm : 0 < m) : (caterpillarGraph m).IsTree where
  connected :=
    { preconnected := fun u v ↦
        ⟨(walkFromCaterpillarRoot m hm u).reverse.append (walkFromCaterpillarRoot m hm v)⟩
      nonempty := ⟨caterpillarRoot m hm⟩ }
  isAcyclic := by
    intro v₀ c hc
    let dep (x : Fin m × Bool) : ℕ := x.1.val + if x.2 then 1 else 0
    have hne : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image c.support.toFinset dep hne
    have hu : u ∈ c.support := List.mem_toFinset.mp hu_mem
    let c' := c.rotate u hu
    have hc' : c'.IsCycle := hc.rotate hu
    have hsnd_mem : c'.snd ∈ c.support :=
      (Walk.mem_support_rotate_iff c u hu).mp (c'.getVert_mem_support 1)
    have hpen_mem : c'.penultimate ∈ c.support :=
      (Walk.mem_support_rotate_iff c u hu).mp (c'.getVert_mem_support (c'.length - 1))
    have hsnd_le : dep c'.snd ≤ dep u := hu_max c'.snd (List.mem_toFinset.mpr hsnd_mem)
    have hpen_le : dep c'.penultimate ≤ dep u :=
      hu_max c'.penultimate (List.mem_toFinset.mpr hpen_mem)
    have huniq : ∀ w : Fin m × Bool, (caterpillarGraph m).Adj u w → dep w ≤ dep u →
        (u.2 = true ∧ w = (u.1, false)) ∨
        (u.2 = false ∧ w.2 = false ∧ w.1.val + 1 = u.1.val) := by
      intro w hadj hle
      rcases hadj with ⟨hu2, hw2, h | h⟩ | ⟨h1, h2⟩
      · exfalso; simp only [dep, hu2, hw2, Bool.false_eq_true, ↓reduceIte, add_zero] at hle; omega
      · exact Or.inr ⟨hu2, hw2, h⟩
      · cases hu2 : u.2 <;> cases hw2 : w.2
        · exact (h2 (hu2.trans hw2.symm)).elim
        · exfalso
          simp only [dep, hu2, hw2, Bool.false_eq_true, ↓reduceIte, add_zero, h1] at hle
          omega
        · exact Or.inl ⟨rfl, Prod.ext h1.symm hw2⟩
        · exact (h2 (hu2.trans hw2.symm)).elim
    have h1 := huniq c'.snd (c'.adj_snd hc'.not_nil) hsnd_le
    have h2 := huniq c'.penultimate (c'.adj_penultimate hc'.not_nil).symm hpen_le
    rcases h1 with ⟨hu2, hs⟩ | ⟨hu2, hs2, hs1⟩ <;> rcases h2 with ⟨hu2', hp⟩ | ⟨hu2', hp2, hp1⟩
    · exact hc'.snd_ne_penultimate (hs.trans hp.symm)
    · rw [hu2] at hu2'; cases hu2'
    · rw [hu2] at hu2'; cases hu2'
    · exact hc'.snd_ne_penultimate (Prod.ext (Fin.ext (by omega)) (hs2.trans hp2.symm))

private lemma dist_caterpillarRoot (m : ℕ) (hm : 0 < m) (v : Fin m × Bool) :
    (caterpillarGraph m).dist (caterpillarRoot m hm) v =
      v.1.val + if v.2 then 1 else 0 := by
  apply le_antisymm
  · calc
      (caterpillarGraph m).dist (caterpillarRoot m hm) v
        ≤ (walkFromCaterpillarRoot m hm v).length := dist_le _
      _ = v.1.val + if v.2 then 1 else 0 := walkFromCaterpillarRoot_length m hm v
  · obtain ⟨p, hp⟩ := (isTree_caterpillarGraph m hm).connected.exists_walk_length_eq_dist
      (caterpillarRoot m hm) v
    have hwalk : ∀ {a b : Fin m × Bool} (q : (caterpillarGraph m).Walk a b),
        (b.1.val + if b.2 then 1 else 0) ≤ (a.1.val + if a.2 then 1 else 0) + q.length := by
      intro a b q
      induction q with
      | nil => simp
      | cons hadj _ ih =>
        have hstep := caterpillar_depth_step hadj
        simp only [Walk.length_cons]
        omega
    have := hwalk p
    rw [← hp]
    simpa [caterpillarRoot] using this

private lemma isChild_caterpillar_iff (m : ℕ) (hm : 0 < m) (u v : Fin m × Bool) :
    (isTree_caterpillarGraph m hm).IsChild (caterpillarRoot m hm) u v ↔
      u.2 = false ∧ ((v.2 = false ∧ u.1.val + 1 = v.1.val) ∨ (v.2 = true ∧ u.1 = v.1)) := by
  rw [(isTree_caterpillarGraph m hm).isChild_iff_adj_and_dist_eq,
    dist_caterpillarRoot, dist_caterpillarRoot]
  constructor
  · rintro ⟨hadj, hdist⟩
    rcases hadj with ⟨hu, hv, h | h⟩ | ⟨h1, h2⟩
    · exact ⟨hu, Or.inl ⟨hv, h⟩⟩
    · exfalso; simp [hu, hv] at hdist; omega
    · cases hu : u.2 <;> cases hv : v.2
      · exact (h2 (hu.trans hv.symm)).elim
      · exact ⟨rfl, Or.inr ⟨rfl, h1⟩⟩
      · exfalso; simp [hu, hv, h1] at hdist; omega
      · exact (h2 (hu.trans hv.symm)).elim
  · rintro ⟨hu, ⟨hv, h⟩ | ⟨hv, h1⟩⟩
    · exact ⟨Or.inl ⟨hu, hv, Or.inl h⟩, by simp [hu, hv]; omega⟩
    · exact ⟨Or.inr ⟨h1, by rw [hu, hv]; decide⟩, by simp [hu, hv, h1]⟩

private lemma isAncestor_caterpillar_iff (m : ℕ) (hm : 0 < m) (u v : Fin m × Bool) :
    (isTree_caterpillarGraph m hm).IsAncestor (caterpillarRoot m hm) u v ↔
      (u.2 = false ∧ u.1.val ≤ v.1.val) ∨ u = v := by
  have hT := isTree_caterpillarGraph m hm
  set r := caterpillarRoot m hm
  suffices ∀ (d : ℕ) (v : Fin m × Bool), (v.1.val + if v.2 then 1 else 0) = d →
      (hT.IsAncestor r u v ↔ (u.2 = false ∧ u.1.val ≤ v.1.val) ∨ u = v) from
    this (v.1.val + if v.2 then 1 else 0) v rfl
  intro d
  induction d with
  | zero =>
    intro v hv
    have hv2 : v.2 = false := by
      cases hb : v.2 with
      | false => rfl
      | true => simp [hb] at hv
    have hv1 : v.1.val = 0 := by
      simp only [hv2, Bool.false_eq_true, ↓reduceIte, add_zero] at hv
      exact hv
    have hvr : v = r := Prod.ext (Fin.ext hv1) hv2
    subst hvr
    rw [hT.isAncestor_root_iff]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨hu2, hu1⟩ | h)
      · exact Prod.ext (Fin.ext (Nat.eq_zero_of_le_zero hu1)) hu2
      · exact h
  | succ k ih =>
    intro v hv
    cases hv2 : v.2 with
    | true =>
      let p : Fin m × Bool := (v.1, false)
      have hchild : hT.IsChild r p v :=
        (isChild_caterpillar_iff m hm p v).mpr ⟨rfl, Or.inr ⟨hv2, rfl⟩⟩
      have hne : v ≠ r := hchild.ne_root
      rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hne,
        hT.isAncestor_treeParent_of_isChild hchild, ih p (by simp [p, hv2] at hv ⊢; omega)]
      constructor
      · rintro (rfl | ⟨hu2, hu1⟩ | rfl)
        · exact Or.inr rfl
        · exact Or.inl ⟨hu2, hu1⟩
        · exact Or.inl ⟨rfl, le_rfl⟩
      · rintro (⟨hu2, hu1⟩ | rfl)
        · exact Or.inr (Or.inl ⟨hu2, hu1⟩)
        · exact Or.inl rfl
    | false =>
      have hv1_pos : 0 < v.1.val := by simp [hv2] at hv; omega
      let p : Fin m × Bool := (⟨v.1.val - 1, by omega⟩, false)
      have hchild : hT.IsChild r p v :=
        (isChild_caterpillar_iff m hm p v).mpr ⟨rfl, Or.inl ⟨hv2, by dsimp [p]; omega⟩⟩
      have hne : v ≠ r := hchild.ne_root
      rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hne,
        hT.isAncestor_treeParent_of_isChild hchild, ih p (by simp [p, hv2] at hv ⊢; omega)]
      constructor
      · rintro (rfl | ⟨hu2, hu1⟩ | rfl)
        · exact Or.inr rfl
        · exact Or.inl ⟨hu2, by dsimp [p] at hu1; omega⟩
        · exact Or.inl ⟨rfl, by dsimp [p]; omega⟩
      · rintro (⟨hu2, hu1⟩ | rfl)
        · by_cases heq : u.1.val = v.1.val
          · exact Or.inl (Prod.ext (Fin.ext heq) (hu2.trans hv2.symm))
          · exact Or.inr (Or.inl ⟨hu2, by dsimp [p]; omega⟩)
        · exact Or.inl rfl

private def caterpillarTailLeaves (m k : ℕ) : Finset (Fin m × Bool) :=
  (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val).image fun i : Fin m ↦ (i, true)

private lemma card_caterpillarTailLeaves (m k : ℕ) :
    (caterpillarTailLeaves m k).card = m - k := by
  rw [caterpillarTailLeaves, Finset.card_image_of_injective]
  · have hbij : (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val).card =
        (Finset.Ico k m).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro j hj
        obtain ⟨hkj, hjm⟩ := Finset.mem_Ico.mp hj
        exact ⟨⟨j, hjm⟩, by simp [hkj], rfl⟩
    rw [hbij, Nat.card_Ico]
  · intro i j h; exact congrArg Prod.fst h

private lemma caterpillarTailLeaves_cost_ge (m : ℕ) (hm : 0 < m) :
    ∀ (f k : ℕ), 1 ≤ f → k + f ≤ m →
      ∃ hM : (caterpillarTailLeaves m k).Nonempty,
        f * (2 * (m - k) - f + 1) ≤
          2 * recursiveScanCost (isTree_caterpillarGraph m hm) (caterpillarRoot m hm)
            (caterpillarTailLeaves m k) hM f := by
  have hT := isTree_caterpillarGraph m hm
  set r := caterpillarRoot m hm
  intro f
  induction f with
  | zero => intro _ h0; omega
  | succ f' ih =>
    intro k _ hkf
    have hkm : k < m := by omega
    let M_k := caterpillarTailLeaves m k
    have hne : M_k.Nonempty :=
      ⟨(⟨k, hkm⟩, true), Finset.mem_image.mpr ⟨⟨k, hkm⟩, by simp, rfl⟩⟩
    refine ⟨hne, ?_⟩
    cases f' with
    | zero =>
      by_cases hlast : k + 1 = m
      · have hcard : M_k.card = 1 := by
          rw [card_caterpillarTailLeaves m k]; omega
        have hlca_mem : lca hT r M_k hne ∈ M_k := by
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
          have hlca_eq : lca hT r M_k hne = v := by
            rw [lca_eq_iff]
            refine ⟨fun w hw ↦ ?_, fun u hu ↦ hu v (by rw [hv]; exact Finset.mem_singleton_self v)⟩
            rw [hv, Finset.mem_singleton] at hw
            subst hw
            exact hT.isAncestor_refl r w
          rw [hlca_eq, hv]
          exact Finset.mem_singleton_self v
        rw [recursiveScanCost_of_lca_mem hT r hne 1 hlca_mem, hcard]
        omega
      · have hk1 : k + 1 < m := by omega
        have hlca : lca hT r M_k hne = (⟨k, hkm⟩, false) := by
          rw [lca_eq_iff]
          refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact (isAncestor_caterpillar_iff m hm _ _).mpr (Or.inl ⟨rfl, hi⟩)
          · have h0 := (isAncestor_caterpillar_iff m hm w (⟨k, hkm⟩, true)).mp
              (hw _ (Finset.mem_image.mpr ⟨⟨k, hkm⟩, by simp, rfl⟩))
            have h1 := (isAncestor_caterpillar_iff m hm w (⟨k + 1, hk1⟩, true)).mp
              (hw _ (Finset.mem_image.mpr ⟨⟨k + 1, hk1⟩, by simp, rfl⟩))
            rw [isAncestor_caterpillar_iff]
            rcases h0 with ⟨hw2, hw1⟩ | rfl
            · exact Or.inl ⟨hw2, hw1⟩
            · rcases h1 with ⟨hw2, _⟩ | hEq
              · cases hw2
              · have := congrArg (fun x : Fin m × Bool ↦ x.1.val) hEq; simp at this
        have hnot : lca hT r M_k hne ∉ M_k := by
          rw [hlca]
          simp only [M_k, caterpillarTailLeaves, Finset.mem_image]
          rintro ⟨_, _, hEq⟩
          have := congrArg Prod.snd hEq
          cases this
        have h2 := two_le_card_activeChildren_of_lca_not_mem hT r hne hnot
        rw [recursiveScanCost_of_lt_card hT r hne 1 hnot (by omega),
          card_caterpillarTailLeaves m k]
        omega
    | succ f'' =>
      have hk1 : k + 1 < m := by omega
      have hlca : lca hT r M_k hne = (⟨k, hkm⟩, false) := by
        rw [lca_eq_iff]
        refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact (isAncestor_caterpillar_iff m hm _ _).mpr (Or.inl ⟨rfl, hi⟩)
        · have h0 := (isAncestor_caterpillar_iff m hm w (⟨k, hkm⟩, true)).mp
            (hw _ (Finset.mem_image.mpr ⟨⟨k, hkm⟩, by simp, rfl⟩))
          have h1 := (isAncestor_caterpillar_iff m hm w (⟨k + 1, hk1⟩, true)).mp
            (hw _ (Finset.mem_image.mpr ⟨⟨k + 1, hk1⟩, by simp, rfl⟩))
          rw [isAncestor_caterpillar_iff]
          rcases h0 with ⟨hw2, hw1⟩ | rfl
          · exact Or.inl ⟨hw2, hw1⟩
          · rcases h1 with ⟨hw2, _⟩ | hEq
            · cases hw2
            · have := congrArg (fun x : Fin m × Bool ↦ x.1.val) hEq; simp at this
      have hnot : lca hT r M_k hne ∉ M_k := by
        rw [hlca]
        simp only [M_k, caterpillarTailLeaves, Finset.mem_image]
        rintro ⟨_, _, hEq⟩
        have := congrArg Prod.snd hEq
        cases this
      let c_leaf : Fin m × Bool := (⟨k, hkm⟩, true)
      let c_spine : Fin m × Bool := (⟨k + 1, hk1⟩, false)
      have hc_ne : c_leaf ≠ c_spine := by
        intro hEq; have := congrArg Prod.snd hEq; cases this
      have hsec_leaf : sectorPart hT r M_k c_leaf = {c_leaf} := by
        ext v
        rw [mem_sectorPart_iff, Finset.mem_singleton, isAncestor_caterpillar_iff]
        constructor
        · rintro ⟨_, ⟨h2, _⟩ | rfl⟩
          · cases h2
          · rfl
        · rintro rfl
          exact ⟨Finset.mem_image.mpr ⟨⟨k, hkm⟩, by simp, rfl⟩, Or.inr rfl⟩
      have hsec_spine : sectorPart hT r M_k c_spine = caterpillarTailLeaves m (k + 1) := by
        ext v
        rw [mem_sectorPart_iff, isAncestor_caterpillar_iff]
        constructor
        · rintro ⟨hvM, ⟨-, hle⟩ | rfl⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvM
            exact Finset.mem_image.mpr ⟨i, by simp; dsimp [c_spine] at hle; omega, rfl⟩
          · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hvM
            have := congrArg Prod.snd hEq; cases this
        · intro hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨Finset.mem_image.mpr ⟨i, by simp; omega, rfl⟩, Or.inl ⟨rfl, hi⟩⟩
      obtain ⟨hne_next, hih⟩ := ih (k + 1) (Nat.succ_pos f'') (by omega)
      have hU_eq : activeChildren hT r M_k (lca hT r M_k hne) = {c_leaf, c_spine} := by
        rw [hlca]
        ext c
        rw [mem_activeChildren_iff, Finset.mem_insert, Finset.mem_singleton,
          isChild_caterpillar_iff]
        constructor
        · rintro ⟨⟨-, ⟨hc2, hc1⟩ | ⟨hc2, hc1⟩⟩, _⟩
          · exact Or.inr (Prod.ext (Fin.ext hc1.symm) hc2)
          · exact Or.inl (Prod.ext hc1.symm hc2)
        · rintro (rfl | rfl)
          · exact ⟨⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, by rw [hsec_leaf]; exact Finset.singleton_nonempty _⟩
          · exact ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, by rw [hsec_spine]; exact hne_next⟩
      have hU_card : (activeChildren hT r M_k (lca hT r M_k hne)).card = 2 := by
        rw [hU_eq, Finset.card_pair hc_ne]
      rw [recursiveScanCost_recurse hT r hne (f'' + 2) hnot (by omega)]
      have hmem_spine : c_spine ∈ activeChildren hT r M_k (lca hT r M_k hne) := by
        rw [hU_eq]; simp
      have hterm_le :
          recursiveScanCost hT r (caterpillarTailLeaves m (k + 1)) hne_next (f'' + 1) ≤
            ∑ u ∈ (activeChildren hT r M_k (lca hT r M_k hne)).attach,
              recursiveScanCost hT r (sectorPart hT r M_k u.1)
                (((mem_activeChildren_iff hT r).mp u.2).2)
                (f'' + 2 - (activeChildren hT r M_k (lca hT r M_k hne)).card + 1) := by
        have hsing := Finset.single_le_sum
          (f := fun u : {x // x ∈ activeChildren hT r M_k (lca hT r M_k hne)} ↦
            recursiveScanCost hT r (sectorPart hT r M_k u.1)
              (((mem_activeChildren_iff hT r).mp u.2).2)
              (f'' + 2 - (activeChildren hT r M_k (lca hT r M_k hne)).card + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨c_spine, hmem_spine⟩)
        have hparam : f'' + 2 - (activeChildren hT r M_k (lca hT r M_k hne)).card + 1 = f'' + 1 :=
          by omega
        have heq_term :
            recursiveScanCost hT r (sectorPart hT r M_k c_spine)
              (((mem_activeChildren_iff hT r).mp hmem_spine).2)
              (f'' + 2 - (activeChildren hT r M_k (lca hT r M_k hne)).card + 1) =
            recursiveScanCost hT r (caterpillarTailLeaves m (k + 1)) hne_next (f'' + 1) :=
          recursiveScanCost_congr hsec_spine hparam
        rwa [heq_term] at hsing
      have hcard_Mk : M_k.card = m - k := card_caterpillarTailLeaves m k
      have harith : (f'' + 1 + 1) * (2 * (m - k) - (f'' + 1 + 1) + 1) =
          2 * (m - k) + (f'' + 1) * (2 * (m - (k + 1)) - (f'' + 1) + 1) := by
        set t := 2 * (m - k) - (f'' + 2)
        have ht1 : 2 * (m - k) - (f'' + 1 + 1) + 1 = t + 1 := by omega
        have ht2 : 2 * (m - (k + 1)) - (f'' + 1) + 1 = t := by omega
        have h2d : 2 * (m - k) = t + (f'' + 2) := by omega
        rw [ht1, ht2, h2d]
        calc
          (f'' + 1 + 1) * (t + 1) = (f'' + 1 + 1) * t + (f'' + 1 + 1) := Nat.mul_succ _ _
          _ = t + (f'' + 1) * t + (f'' + 2) := by
              rw [Nat.succ_mul, Nat.add_comm ((f'' + 1) * t) t]
          _ = t + (f'' + 2) + (f'' + 1) * t := by omega
      omega

/-- Exact lower bound on the caterpillar tree (`main.tex:400-418`): for `1 ≤ f ≤ m`, the
recursive scan cost of Algorithm `A` on `caterpillarGraph m` (`2m` vertices) with `m` marked
leaves is at least `f · (2m - f + 1) / 2`. -/
theorem caterpillar_recursiveScanCost_ge (m f : ℕ) (hf : 1 ≤ f) (hfm : f ≤ m) :
    ∃ hM : (caterpillarLeaves m).Nonempty,
      f * (2 * m - f + 1) ≤
        2 * recursiveScanCost (isTree_caterpillarGraph m (by omega))
          (caterpillarRoot m (by omega)) (caterpillarLeaves m) hM f := by
  have htail : caterpillarTailLeaves m 0 = caterpillarLeaves m := by
    ext v
    simp [caterpillarTailLeaves, caterpillarLeaves]
  obtain ⟨hM0, hge⟩ := caterpillarTailLeaves_cost_ge m (by omega) f 0 hf (by omega)
  refine ⟨htail ▸ hM0, ?_⟩
  have hcost : recursiveScanCost (isTree_caterpillarGraph m (by omega))
      (caterpillarRoot m (by omega)) (caterpillarLeaves m) (htail ▸ hM0) f =
      recursiveScanCost (isTree_caterpillarGraph m (by omega))
        (caterpillarRoot m (by omega)) (caterpillarTailLeaves m 0) hM0 f :=
    recursiveScanCost_congr htail.symm rfl
  rw [hcost]
  simpa using hge

/-- Disproof of a uniform `O(|M|)` bound for the recursive implementation in Claim 7
(`main.tex:374-419`): there is no constant `C` bounding `recursiveScanCost` by `C · |M|`
uniformly over all rooted trees `T`, nonempty marked sets `M`, and `f ≥ 1`. -/
theorem not_exists_linear_recursiveScanCost :
    ¬ ∃ C : ℕ, ∀ (V : Type) [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (s : V)
      (M : Finset V) (hM : M.Nonempty) (f : ℕ), 1 ≤ f →
      recursiveScanCost hT s M hM f ≤ C * M.card := by
  rintro ⟨C, hC⟩
  let m := 2 * C + 2
  obtain ⟨hM, hge⟩ := caterpillar_recursiveScanCost_ge m m (by omega) le_rfl
  have hup := hC (Fin m × Bool) (caterpillarGraph m) (isTree_caterpillarGraph m (by omega))
    (caterpillarRoot m (by omega)) (caterpillarLeaves m) hM m (by omega)
  rw [card_caterpillarLeaves] at hup
  have hsq : m * (m + 1) ≤ m * (2 * C) := by
    have h1 : 2 * m - m + 1 = m + 1 := by omega
    rw [h1] at hge
    have h2 : 2 * (C * m) = m * (2 * C) := by
      rw [Nat.mul_comm C m, ← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc]
    omega
  have hle := Nat.le_of_mul_le_mul_left hsq (by omega : 0 < m)
  omega

/-- Non-degenerate intended-domain joint witness for the main combinatorial theorems: on the
7-vertex complete binary tree of height `2` with all `4` leaves marked, `|FLCA(M, 2)| = 2 = 2^1`
and `|FLCA(M, 3)| = 4 = 2^2`, with unique optimality under both vertex and mixed vertex-edge
faults. -/
theorem flca_nondegenerate_witness :
    let hT := isTree_completeBinaryTreeGraph 2
    let s := completeBinaryTreeRoot 2
    let M := completeBinaryTreeLeaves 2
    ∃ hM : M.Nonempty,
      Fintype.card (BinaryTreeVertex 2) = 7 ∧
      M.card = 4 ∧
      (algFLCA hT s M hM 2).card = 2 ∧
      (algFLCA hT s M hM 3).card = 4 ∧
      IsOptimalFLCA hT s 2 M (algFLCA hT s M hM 2) ∧
      MixedFaultEquiv (completeBinaryTreeGraph 2) s 2 (algFLCA hT s M hM 2) M := by
  obtain ⟨hM, hc2⟩ :=
    card_algFLCA_completeBinaryTreeLeaves (h := 2) (f := 2) (by decide) (by decide)
  obtain ⟨hM3, hc3⟩ :=
    card_algFLCA_completeBinaryTreeLeaves (h := 2) (f := 3) (by decide) (by decide)
  refine ⟨hM, by rw [card_binaryTreeVertex]; decide, by rw [card_completeBinaryTreeLeaves]; decide,
    by simpa using hc2, by simpa using hc3,
    isOptimalFLCA_algFLCA _ _ hM (by decide),
    (mixedFaultEquiv_iff_faultEquiv (isTree_completeBinaryTreeGraph 2) _ _ _ _).mpr
      (claim_fault_equivalent _ _ hM (by decide))⟩

end RecursiveScanCostAnalysis

end Papers.arxiv_2411_11049
