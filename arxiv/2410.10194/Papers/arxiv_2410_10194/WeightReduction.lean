module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10194.WireCodeDistance

/-!
# Wire Code Weight & Degree Reduction (Section 2.5) and Tree Combinators

This module formalizes:
1. Prefix-sum block concatenation (`prefixOffset`, `prefixEquiv`).
2. Canonical trivalent check-tree combinators (`pathTree`, `trivPortNode`, `attachSpokes`)
   preserving `portDeg + edgeDeg ≤ 3`.
3. **Theorem `thm:WeightReduction`** (Section 2.5): minimal-overhead weight- and degree-reduction
   wire code taking any `[[n, k, d]]` stabilizer code of max weight $\omega$ and max degree $\delta$
   to an `[[n_wire, k, d_wire]]` subsystem code with $n_{\mathrm{wire}} \le (2\delta + 1)n$,
   $k_{\mathrm{wire}} = k$, $d_{\mathrm{in}} \le \omega d_{\mathrm{wire}}$, check weight $\le 3$,
   and multi-qubit degree $\le 3$.

## Main definitions

* `Papers.arxiv_2410_10194.prefixEquiv`: order-preserving bijection
  `(Σ r : Fin w, Fin (len r)) ≃ Fin (∑ r, len r)`.
* `Papers.arxiv_2410_10194.pathTree`, `Papers.arxiv_2410_10194.trivPortNode`,
  `Papers.arxiv_2410_10194.attachSpokes`: trivalent check-tree combinators.
* `Papers.arxiv_2410_10194.weightReductionSpec`: minimal-overhead weight- and degree-reduction
  wire code specification (Section 2.5).

## Main results

* `Papers.arxiv_2410_10194.card_trivPortNode_add_edgeDeg_le_three`,
  `Papers.arxiv_2410_10194.card_spokeTip_add_edgeDeg_le_three`: degree-3 preservation.
* `Papers.arxiv_2410_10194.wire_code_weight_reduction` (**Theorem `thm:WeightReduction`**).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 2.5
(lines 779–828).
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

/-! ### 1. Prefix-sum concatenation equivalence for finite blocks -/

/-- Prefix sum `∑ i : Fin w with i.val < k, len i`. -/
def prefixOffset {w : ℕ} (len : Fin w → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin w, if i.val < k then len i else 0

theorem prefixOffset_zero {w : ℕ} (len : Fin w → ℕ) : prefixOffset len 0 = 0 := by
  simp [prefixOffset]

theorem prefixOffset_self {w : ℕ} (len : Fin w → ℕ) :
    prefixOffset len w = ∑ i : Fin w, len i := by
  simp only [prefixOffset]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

theorem prefixOffset_succ {w : ℕ} (len : Fin w → ℕ) (r : Fin w) :
    prefixOffset len (r.val + 1) = prefixOffset len r.val + len r := by
  simp only [prefixOffset]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hrlt : r.val < r.val + 1 := Nat.lt_succ_self r.val
  simp only [hrlt, ↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  simp only [Nat.lt_irrefl, ↓reduceIte, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ r := (Finset.mem_erase.mp hi).1
  have hne_val : i.val ≠ r.val := fun h ↦ hne (Fin.ext h)
  have hiff : i.val < r.val + 1 ↔ i.val < r.val := by omega
  simp [hiff]

theorem prefixOffset_mono {w : ℕ} (len : Fin w → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixOffset len a ≤ prefixOffset len b := by
  simp only [prefixOffset]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs <;> omega

theorem prefixOffset_add_lt {w : ℕ} (len : Fin w → ℕ) (r : Fin w) (t : Fin (len r)) :
    prefixOffset len r.val + t.val < ∑ i : Fin w, len i := by
  have h1 : prefixOffset len r.val + t.val < prefixOffset len (r.val + 1) := by
    rw [prefixOffset_succ]; omega
  have h2 : prefixOffset len (r.val + 1) ≤ prefixOffset len w :=
    prefixOffset_mono len r.isLt
  rw [prefixOffset_self] at h2
  omega

/-- Canonical bijection between `Σ r : Fin w, Fin (len r)` and `Fin (∑ r : Fin w, len r)`
preserving block order. -/
def prefixEquiv {w : ℕ} (len : Fin w → ℕ) :
    (Σ r : Fin w, Fin (len r)) ≃ Fin (∑ r : Fin w, len r) where
  toFun p := ⟨prefixOffset len p.1.val + p.2.val, prefixOffset_add_lt len p.1 p.2⟩
  invFun idx := by
    have hne :
        (Finset.univ.filter fun r : Fin w ↦ idx.val < prefixOffset len (r.val + 1)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hge : ∀ k : ℕ, k ≤ w → prefixOffset len k ≤ idx.val := by
        intro k
        induction k with
        | zero => intro _; rw [prefixOffset_zero]; exact Nat.zero_le _
        | succ k _ =>
          intro hk
          let r : Fin w := ⟨k, by omega⟩
          have hr_not : r ∉ Finset.univ.filter
              (fun r : Fin w ↦ idx.val < prefixOffset len (r.val + 1)) := by
            rw [h]; exact Finset.notMem_empty _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr_not
          exact hr_not
      have := hge w (le_refl w)
      rw [prefixOffset_self] at this
      omega
    let r := (Finset.univ.filter fun r : Fin w ↦ idx.val < prefixOffset len (r.val + 1)).min' hne
    have hr_lt : idx.val < prefixOffset len (r.val + 1) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hr_ge : prefixOffset len r.val ≤ idx.val := by
      rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
      · rw [hr0, prefixOffset_zero]; exact Nat.zero_le _
      · let rPrev : Fin w := ⟨r.val - 1, by omega⟩
        have hrp_lt : rPrev < r := by change r.val - 1 < r.val; omega
        have hrp_not : rPrev ∉ Finset.univ.filter
            (fun r : Fin w ↦ idx.val < prefixOffset len (r.val + 1)) :=
          fun hm ↦ not_le_of_gt hrp_lt (Finset.min'_le _ _ hm)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrp_not
        have heq : rPrev.val + 1 = r.val := by dsimp [rPrev]; omega
        rw [heq] at hrp_not
        exact hrp_not
    have ht_lt : idx.val - prefixOffset len r.val < len r := by
      rw [prefixOffset_succ] at hr_lt; omega
    exact ⟨r, ⟨idx.val - prefixOffset len r.val, ht_lt⟩⟩
  left_inv p := by
    rcases p with ⟨r, t⟩
    dsimp only
    set S := Finset.univ.filter fun r' : Fin w ↦
      prefixOffset len r.val + t.val < prefixOffset len (r'.val + 1)
    have hmem_r : r ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, prefixOffset_succ]
      omega
    have hmin_eq : S.min' ⟨r, hmem_r⟩ = r := by
      refine le_antisymm (Finset.min'_le S r hmem_r) ?_
      by_contra hlt
      push Not at hlt
      let m := S.min' ⟨r, hmem_r⟩
      have hm_lt : m.val < r.val := hlt
      have hm_mem : prefixOffset len r.val + t.val < prefixOffset len (m.val + 1) :=
        (Finset.mem_filter.mp (Finset.min'_mem S ⟨r, hmem_r⟩)).2
      have hmono : prefixOffset len (m.val + 1) ≤ prefixOffset len r.val :=
        prefixOffset_mono len (by omega)
      omega
    refine Sigma.ext hmin_eq ?_
    dsimp only
    exact (Fin.heq_ext_iff (by rw [hmin_eq])).mpr (by dsimp only; rw [hmin_eq]; omega)
  right_inv idx := by
    dsimp only
    ext
    dsimp only
    set S := Finset.univ.filter fun r : Fin w ↦ idx.val < prefixOffset len (r.val + 1)
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hge : ∀ k : ℕ, k ≤ w → prefixOffset len k ≤ idx.val := by
        intro k
        induction k with
        | zero => intro _; rw [prefixOffset_zero]; exact Nat.zero_le _
        | succ k _ =>
          intro hk
          let r : Fin w := ⟨k, by omega⟩
          have hr_not : r ∉ S := by rw [h]; exact Finset.notMem_empty _
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr_not
          exact hr_not
      have := hge w (le_refl w); rw [prefixOffset_self] at this; omega
    let r := S.min' hne
    have hr_ge : prefixOffset len r.val ≤ idx.val := by
      rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
      · rw [hr0, prefixOffset_zero]; exact Nat.zero_le _
      · let rPrev : Fin w := ⟨r.val - 1, by omega⟩
        have hrp_lt : rPrev < r := by change r.val - 1 < r.val; omega
        have hrp_not : rPrev ∉ S :=
          fun hm ↦ not_le_of_gt hrp_lt (Finset.min'_le S _ hm)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrp_not
        have heq : rPrev.val + 1 = r.val := by dsimp [rPrev]; omega
        rw [heq] at hrp_not; exact hrp_not
    change prefixOffset len r.val + (idx.val - prefixOffset len r.val) = idx.val
    omega

theorem prefixEquiv_apply_val {w : ℕ} (len : Fin w → ℕ) (r : Fin w) (t : Fin (len r)) :
    (prefixEquiv len ⟨r, t⟩).val = prefixOffset len r.val + t.val := by rfl

/-! ### 2. Path check-trees (`pathTree`) and spoke-attachment (`attachSpokes`) -/

/-- Path check-tree on `m + 1` nodes `0 — 1 — ⋯ — m` with `m` ancilla edges. -/
@[expose] def pathTree (m : ℕ) : CheckTree where
  numAnc := m
  parent v := ⟨v.val - 1, by omega⟩
  parent_zero := by ext; simp
  parent_lt v hv := by
    have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
    dsimp only; omega

@[simp] theorem numAnc_pathTree (m : ℕ) : (pathTree m).numAnc = m := by rfl

theorem parent_pathTree_val (m : ℕ) (v : Fin ((pathTree m).numAnc + 1)) :
    ((pathTree m).parent v).val = v.val - 1 := by rfl

theorem edgeDeg_pathTree_zero (v : Fin ((pathTree 0).numAnc + 1)) :
    (pathTree 0).edgeDeg v = 0 := by
  rw [CheckTree.edgeDeg_eq]
  have hnum := numAnc_pathTree 0
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ ↦ ?_)
  have := e.isLt; omega

theorem edgeDeg_pathTree_le_one_of_endpoint {m : ℕ} (v : Fin ((pathTree m).numAnc + 1))
    (hv : v.val = 0 ∨ v.val = m) : (pathTree m).edgeDeg v ≤ 1 := by
  rw [CheckTree.edgeDeg_eq]
  have hnum := numAnc_pathTree m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : (Finset.univ.filter fun e : Fin (pathTree 0).numAnc ↦
        (pathTree 0).incident v e) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun e _ ↦ by have := e.isLt; omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · rcases hv with hv0 | hvm
    · have hsub :
          (Finset.univ.filter fun e : Fin (pathTree m).numAnc ↦ (pathTree m).incident v e) ⊆
            {⟨0, by omega⟩} := by
        intro e he
        have hinc := (CheckTree.incident_iff ..).mp (Finset.mem_filter.mp he).2
        rw [Finset.mem_singleton]
        rcases hinc with h1 | h2
        · exfalso; have := congrArg Fin.val h1; simp [hv0] at this
        · have := congrArg Fin.val h2
          rw [parent_pathTree_val] at this
          ext; dsimp only; simp only [Fin.val_succ] at this; omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub :
          (Finset.univ.filter fun e : Fin (pathTree m).numAnc ↦ (pathTree m).incident v e) ⊆
            {⟨m - 1, by omega⟩} := by
        intro e he
        have hinc := (CheckTree.incident_iff ..).mp (Finset.mem_filter.mp he).2
        rw [Finset.mem_singleton]
        rcases hinc with h1 | h2
        · have := congrArg Fin.val h1
          simp only [Fin.val_succ] at this
          ext; dsimp only; omega
        · exfalso; have := congrArg Fin.val h2
          rw [parent_pathTree_val] at this
          simp only [Fin.val_succ] at this; omega
      exact (Finset.card_le_card hsub).trans (by simp)

theorem edgeDeg_pathTree_le_two (m : ℕ) (v : Fin ((pathTree m).numAnc + 1)) :
    (pathTree m).edgeDeg v ≤ 2 := by
  rw [CheckTree.edgeDeg_eq]
  have hnum := numAnc_pathTree m
  let S : Finset (Fin (pathTree m).numAnc) :=
    (if h1 : v.val < (pathTree m).numAnc then {⟨v.val, h1⟩} else ∅) ∪
    (if h2 : 0 < v.val then {⟨v.val - 1, by have := v.isLt; omega⟩} else ∅)
  have hsub :
      (Finset.univ.filter fun e : Fin (pathTree m).numAnc ↦ (pathTree m).incident v e) ⊆ S := by
    intro e he
    have hinc := (CheckTree.incident_iff ..).mp (Finset.mem_filter.mp he).2
    rcases hinc with h1 | h2
    · have hv : v.val = e.val + 1 := congrArg Fin.val h1
      have hpos : 0 < v.val := by omega
      refine Finset.mem_union_right _ ?_
      simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
      ext; dsimp only; omega
    · have hv : v.val = e.val := by
        have := congrArg Fin.val h2
        rw [parent_pathTree_val] at this
        simp only [Fin.val_succ] at this; omega
      have hlt : v.val < (pathTree m).numAnc := hv ▸ e.isLt
      refine Finset.mem_union_left _ ?_
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      ext; exact hv.symm
  have hS : S.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have c1 :
        (if h1 : v.val < (pathTree m).numAnc then ({⟨v.val, h1⟩} :
          Finset (Fin (pathTree m).numAnc)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have c2 :
        (if h2 : 0 < v.val then ({⟨v.val - 1, by have := v.isLt; omega⟩} :
          Finset (Fin (pathTree m).numAnc)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega
  exact (Finset.card_le_card hsub).trans hS

/-- Trivalent port-assignment `r ↦ min (r - 1) (w - 3)` mapping `Fin w` onto
`Fin ((pathTree (w - 3)).numAnc + 1)`. -/
def trivPortNode (w : ℕ) (r : Fin w) : Fin ((pathTree (w - 3)).numAnc + 1) :=
  ⟨min (r.val - 1) (w - 3), by rw [numAnc_pathTree]; omega⟩

theorem trivPortNode_val (w : ℕ) (r : Fin w) :
    (trivPortNode w r).val = min (r.val - 1) (w - 3) := by rfl

/-- At every node `v` of `pathTree (w - 3)`, the number of assigned ports under `trivPortNode w`
plus `edgeDeg v` is at most `3`. -/
theorem card_trivPortNode_add_edgeDeg_le_three (w : ℕ) (v : Fin ((pathTree (w - 3)).numAnc + 1)) :
    (Finset.univ.filter fun r : Fin w ↦ trivPortNode w r = v).card +
      (pathTree (w - 3)).edgeDeg v ≤ 3 := by
  have hnum := numAnc_pathTree (w - 3)
  by_cases hw : w ≤ 3
  · have hm0 : w - 3 = 0 := by omega
    have hed : (pathTree (w - 3)).edgeDeg v = 0 := by
      rw [CheckTree.edgeDeg_eq]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ ↦ ?_)
      have := e.isLt; omega
    have hcard : (Finset.univ.filter fun r : Fin w ↦ trivPortNode w r = v).card ≤ w := by
      calc _ ≤ (Finset.univ : Finset (Fin w)).card := Finset.card_filter_le _ _
        _ = w := Fintype.card_fin w
    omega
  · push Not at hw
    by_cases hv0 : v.val = 0
    · have hed : (pathTree (w - 3)).edgeDeg v ≤ 1 :=
        edgeDeg_pathTree_le_one_of_endpoint v (Or.inl hv0)
      have hsub : (Finset.univ.filter fun r : Fin w ↦ trivPortNode w r = v) ⊆
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        intro r hr
        have heq := congrArg Fin.val (Finset.mem_filter.mp hr).2
        simp only [trivPortNode_val, hv0] at heq
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases (show r.val = 0 ∨ r.val = 1 by omega) with h0 | h1
        · left; exact Fin.ext h0
        · right; exact Fin.ext h1
      have hc : (Finset.univ.filter fun r : Fin w ↦ trivPortNode w r = v).card ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    · by_cases hvm : v.val = w - 3
      · have hed : (pathTree (w - 3)).edgeDeg v ≤ 1 :=
          edgeDeg_pathTree_le_one_of_endpoint v (Or.inr hvm)
        have hsub : (Finset.univ.filter fun r : Fin w ↦ trivPortNode w r = v) ⊆
            {⟨w - 2, by omega⟩, ⟨w - 1, by omega⟩} := by
          intro r hr
          have heq := congrArg Fin.val (Finset.mem_filter.mp hr).2
          simp only [trivPortNode_val, hvm] at heq
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases (show r.val = w - 2 ∨ r.val = w - 1 by omega) with h1 | h2
          · left; exact Fin.ext h1
          · right; exact Fin.ext h2
        have hc : (Finset.univ.filter fun r : Fin w ↦ trivPortNode w r = v).card ≤ 2 :=
          (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      · have hed : (pathTree (w - 3)).edgeDeg v ≤ 2 := edgeDeg_pathTree_le_two (w - 3) v
        have hsub : (Finset.univ.filter fun r : Fin w ↦ trivPortNode w r = v) ⊆
            {⟨v.val + 1, by omega⟩} := by
          intro r hr
          have heq := congrArg Fin.val (Finset.mem_filter.mp hr).2
          simp only [trivPortNode_val] at heq
          rw [Finset.mem_singleton]
          exact Fin.ext (by dsimp only; omega)
        have hc : (Finset.univ.filter fun r : Fin w ↦ trivPortNode w r = v).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        omega

/-- Attach `w` spokes of lengths `spokeLen r` to base nodes `base r` of a base `CheckTree` `T₀`.
Nodes `0 .. T₀.numAnc` are the original nodes of `T₀`; nodes `T₀.numAnc + 1 + prefixEquiv (r, t)`
are the spoke nodes (with `t = 0` having parent `base r`, and `t + 1` having parent `(r, t)`). -/
@[expose] def attachSpokes (T₀ : CheckTree) (w : ℕ) (base : Fin w → Fin (T₀.numAnc + 1))
    (spokeLen : Fin w → ℕ) : CheckTree where
  numAnc := T₀.numAnc + ∑ r : Fin w, spokeLen r
  parent v :=
    if h : v.val ≤ T₀.numAnc then
      ⟨(T₀.parent ⟨v.val, by omega⟩).val, by
        have := (T₀.parent ⟨v.val, by omega⟩).isLt; omega⟩
    else
      let idx : Fin (∑ r : Fin w, spokeLen r) := ⟨v.val - (T₀.numAnc + 1), by omega⟩
      let rt := (prefixEquiv spokeLen).symm idx
      if rt.2.val = 0 then
        ⟨(base rt.1).val, by have := (base rt.1).isLt; omega⟩
      else
        ⟨v.val - 1, by omega⟩
  parent_zero := by
    ext
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    have h0 : (⟨0, Nat.zero_lt_succ T₀.numAnc⟩ : Fin (T₀.numAnc + 1)) = 0 := rfl
    rw [h0, T₀.parent_zero]; rfl
  parent_lt v hv := by
    by_cases h : v.val ≤ T₀.numAnc
    · simp only [h, ↓reduceDIte]
      have hv0 : (⟨v.val, by omega⟩ : Fin (T₀.numAnc + 1)) ≠ 0 :=
        fun heq ↦ hv (Fin.ext (by simpa using congrArg Fin.val heq))
      exact T₀.parent_lt _ hv0
    · simp only [h, ↓reduceDIte]
      split_ifs
      · have := (base ((prefixEquiv spokeLen).symm ⟨v.val - (T₀.numAnc + 1), by omega⟩).1).isLt
        dsimp only; omega
      · dsimp only; omega

@[simp] theorem numAnc_attachSpokes (T₀ : CheckTree) (w : ℕ) (base : Fin w → Fin (T₀.numAnc + 1))
    (spokeLen : Fin w → ℕ) :
    (attachSpokes T₀ w base spokeLen).numAnc = T₀.numAnc + ∑ r : Fin w, spokeLen r := by rfl

/-- Node index of the `t`-th node on spoke `r` inside `attachSpokes T₀ w base spokeLen`. -/
def spokeNode (T₀ : CheckTree) {w : ℕ} (base : Fin w → Fin (T₀.numAnc + 1))
    (spokeLen : Fin w → ℕ) (r : Fin w) (t : Fin (spokeLen r)) :
    Fin ((attachSpokes T₀ w base spokeLen).numAnc + 1) :=
  ⟨T₀.numAnc + 1 + (prefixEquiv spokeLen ⟨r, t⟩).val, by
    have hnum := numAnc_attachSpokes T₀ w base spokeLen
    have := (prefixEquiv spokeLen ⟨r, t⟩).isLt; omega⟩

@[simp] theorem spokeNode_val (T₀ : CheckTree) {w : ℕ} (base : Fin w → Fin (T₀.numAnc + 1))
    (spokeLen : Fin w → ℕ) (r : Fin w) (t : Fin (spokeLen r)) :
    (spokeNode T₀ base spokeLen r t).val =
      T₀.numAnc + 1 + (prefixEquiv spokeLen ⟨r, t⟩).val := by rfl

/-- Tip node where port `r` attaches in `attachSpokes T₀ w base spokeLen`: `base r` if
`spokeLen r = 0`, and `spokeNode r (spokeLen r - 1)` otherwise. -/
def spokeTip (T₀ : CheckTree) {w : ℕ} (base : Fin w → Fin (T₀.numAnc + 1))
    (spokeLen : Fin w → ℕ) (r : Fin w) :
    Fin ((attachSpokes T₀ w base spokeLen).numAnc + 1) :=
  if h : spokeLen r = 0 then
    ⟨(base r).val, by
      have hnum := numAnc_attachSpokes T₀ w base spokeLen
      have := (base r).isLt; omega⟩
  else
    spokeNode T₀ base spokeLen r ⟨spokeLen r - 1, by omega⟩

theorem spokeTip_of_eq_zero (T₀ : CheckTree) {w : ℕ} (base : Fin w → Fin (T₀.numAnc + 1))
    (spokeLen : Fin w → ℕ) (r : Fin w) (h : spokeLen r = 0) :
    (spokeTip T₀ base spokeLen r).val = (base r).val := by
  simp [spokeTip, h]

theorem spokeTip_of_ne_zero (T₀ : CheckTree) {w : ℕ} (base : Fin w → Fin (T₀.numAnc + 1))
    (spokeLen : Fin w → ℕ) (r : Fin w) (h : spokeLen r ≠ 0) :
    spokeTip T₀ base spokeLen r = spokeNode T₀ base spokeLen r ⟨spokeLen r - 1, by omega⟩ := by
  simp [spokeTip, h]

theorem parent_attachSpokes_base (T₀ : CheckTree) {w : ℕ} (base : Fin w → Fin (T₀.numAnc + 1))
    (spokeLen : Fin w → ℕ) (v : Fin (T₀.numAnc + 1)) :
    ((attachSpokes T₀ w base spokeLen).parent
      ⟨v.val, by have hnum := numAnc_attachSpokes T₀ w base spokeLen; omega⟩).val =
      (T₀.parent v).val := by
  have hle : v.val ≤ T₀.numAnc := by omega
  simp [attachSpokes, hle]

theorem parent_attachSpokes_spoke_zero (T₀ : CheckTree) {w : ℕ}
    (base : Fin w → Fin (T₀.numAnc + 1)) (spokeLen : Fin w → ℕ)
    (r : Fin w) (hpos : 0 < spokeLen r) :
    ((attachSpokes T₀ w base spokeLen).parent
      (spokeNode T₀ base spokeLen r ⟨0, hpos⟩)).val = (base r).val := by
  have hgt : ¬ ((spokeNode T₀ base spokeLen r ⟨0, hpos⟩).val ≤ T₀.numAnc) := by
    simp only [spokeNode_val]; omega
  simp only [attachSpokes, hgt, ↓reduceDIte]
  have hrt : (prefixEquiv spokeLen).symm
      ⟨(spokeNode T₀ base spokeLen r ⟨0, hpos⟩).val - (T₀.numAnc + 1), by
        simp only [spokeNode_val]; have := (prefixEquiv spokeLen ⟨r, ⟨0, hpos⟩⟩).isLt; omega⟩ =
      ⟨r, ⟨0, hpos⟩⟩ := by
    rw [Equiv.symm_apply_eq]; ext; simp only [spokeNode_val]; omega
  split_ifs with h0
  · simp only [hrt]
  · exfalso; apply h0; rw [hrt]

theorem parent_attachSpokes_spoke_succ (T₀ : CheckTree) {w : ℕ}
    (base : Fin w → Fin (T₀.numAnc + 1)) (spokeLen : Fin w → ℕ)
    (r : Fin w) (t : Fin (spokeLen r)) (ht : t.val ≠ 0) :
    ((attachSpokes T₀ w base spokeLen).parent (spokeNode T₀ base spokeLen r t)).val =
      (spokeNode T₀ base spokeLen r ⟨t.val - 1, by omega⟩).val := by
  have hgt : ¬ ((spokeNode T₀ base spokeLen r t).val ≤ T₀.numAnc) := by
    simp only [spokeNode_val]; omega
  simp only [attachSpokes, hgt, ↓reduceDIte]
  have hrt : (prefixEquiv spokeLen).symm
      ⟨(spokeNode T₀ base spokeLen r t).val - (T₀.numAnc + 1), by
        simp only [spokeNode_val]; have := (prefixEquiv spokeLen ⟨r, t⟩).isLt; omega⟩ =
      ⟨r, t⟩ := by
    rw [Equiv.symm_apply_eq]; ext; simp only [spokeNode_val]; omega
  split_ifs with h0
  · exfalso; rw [hrt] at h0; exact ht h0
  · simp only [spokeNode_val, prefixEquiv_apply_val]; omega

/-- Spoke attachment preserves the degree-3 check-weight bound `portDeg + edgeDeg ≤ 3` at every
node of `attachSpokes T₀ w base spokeLen`. -/
theorem card_spokeTip_add_edgeDeg_le_three (T₀ : CheckTree) {w : ℕ}
    (base : Fin w → Fin (T₀.numAnc + 1)) (spokeLen : Fin w → ℕ)
    (hbase : ∀ v : Fin (T₀.numAnc + 1),
      (Finset.univ.filter fun r : Fin w ↦ base r = v).card + T₀.edgeDeg v ≤ 3)
    (v : Fin ((attachSpokes T₀ w base spokeLen).numAnc + 1)) :
    (Finset.univ.filter fun r : Fin w ↦ spokeTip T₀ base spokeLen r = v).card +
      (attachSpokes T₀ w base spokeLen).edgeDeg v ≤ 3 := by
  let T := attachSpokes T₀ w base spokeLen
  have hnum : T.numAnc = T₀.numAnc + ∑ r : Fin w, spokeLen r :=
    numAnc_attachSpokes T₀ w base spokeLen
  by_cases hv : v.val ≤ T₀.numAnc
  · -- Case 1: `v` is an original base node of `T₀`.
    let v₀ : Fin (T₀.numAnc + 1) := ⟨v.val, by omega⟩
    let E₀ : Finset (Fin T.numAnc) :=
      (Finset.univ.filter fun e₀ : Fin T₀.numAnc ↦ T₀.incident v₀ e₀).map
        ⟨fun e₀ ↦ ⟨e₀.val, by have := e₀.isLt; omega⟩,
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let R_pos : Finset (Fin w) := Finset.univ.filter fun r : Fin w ↦ base r = v₀ ∧ 0 < spokeLen r
    let R_zero : Finset (Fin w) := Finset.univ.filter fun r : Fin w ↦ base r = v₀ ∧ spokeLen r = 0
    let E_spoke : Finset (Fin T.numAnc) :=
      R_pos.attach.image fun ⟨r, hr⟩ ↦
        let hpos : 0 < spokeLen r := (Finset.mem_filter.mp hr).2.2
        ⟨T₀.numAnc + (prefixEquiv spokeLen ⟨r, ⟨0, hpos⟩⟩).val, by
          have := (prefixEquiv spokeLen ⟨r, ⟨0, hpos⟩⟩).isLt; omega⟩
    have hports_sub : (Finset.univ.filter fun r : Fin w ↦ spokeTip T₀ base spokeLen r = v) ⊆
        R_zero := by
      intro r hr
      have htip := (Finset.mem_filter.mp hr).2
      by_cases h0 : spokeLen r = 0
      · have hval := (spokeTip_of_eq_zero T₀ base spokeLen r h0).symm.trans (congrArg Fin.val htip)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, Fin.ext hval, h0⟩
      · exfalso
        have hval := congrArg Fin.val htip
        rw [spokeTip_of_ne_zero T₀ base spokeLen r h0, spokeNode_val] at hval
        omega
    have hedges_sub :
        (Finset.univ.filter fun e : Fin T.numAnc ↦ T.incident v e) ⊆ E₀ ∪ E_spoke := by
      intro e he
      have hinc := (CheckTree.incident_iff ..).mp (Finset.mem_filter.mp he).2
      by_cases he₀ : e.val < T₀.numAnc
      · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨e.val, he₀⟩, ?_, Fin.ext rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (CheckTree.incident_iff ..).mpr ?_⟩
        rcases hinc with h1 | h2
        · left; exact Fin.ext (by simpa [v₀] using congrArg Fin.val h1)
        · right
          have hp := parent_attachSpokes_base T₀ base spokeLen ⟨e.val + 1, by omega⟩
          have heq : (⟨e.val + 1, by omega⟩ : Fin (T.numAnc + 1)) = e.succ := Fin.ext rfl
          rw [heq] at hp
          exact Fin.ext (by simpa [v₀] using (congrArg Fin.val h2).trans hp)
      · refine Finset.mem_union_right _ ?_
        have hgt : e.succ.val ≠ v.val := by simp; omega
        rcases hinc with h1 | h2
        · exact (hgt (congrArg Fin.val h1).symm).elim
        · let idx : Fin (∑ r : Fin w, spokeLen r) := ⟨e.val - T₀.numAnc, by
            have := e.isLt; omega⟩
          let rt := (prefixEquiv spokeLen).symm idx
          have hrt_eq : prefixEquiv spokeLen rt = idx := Equiv.apply_symm_apply _ _
          have he_succ : e.succ = spokeNode T₀ base spokeLen rt.1 rt.2 := by
            ext; simp only [spokeNode_val, hrt_eq, idx, Fin.val_succ]; omega
          rw [he_succ] at h2
          by_cases ht0 : rt.2.val = 0
          · have hpos : 0 < spokeLen rt.1 := by have := rt.2.isLt; omega
            have hrt2 : rt.2 = ⟨0, hpos⟩ := Fin.ext ht0
            rw [hrt2] at h2
            have hp := parent_attachSpokes_spoke_zero T₀ base spokeLen rt.1 hpos
            have hbv : base rt.1 = v₀ := Fin.ext ((congrArg Fin.val h2).trans hp).symm
            have hrmem : rt.1 ∈ R_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv, hpos⟩
            refine Finset.mem_image.mpr ⟨⟨rt.1, hrmem⟩, Finset.mem_attach _ _, ?_⟩
            ext
            have hv1 : (prefixEquiv spokeLen ⟨rt.1, ⟨0, hpos⟩⟩).val = idx.val := by
              rw [← hrt2]; exact congrArg Fin.val hrt_eq
            dsimp only; rw [hv1]; dsimp [idx]; omega
          · exfalso
            have hp := parent_attachSpokes_spoke_succ T₀ base spokeLen rt.1 rt.2 ht0
            have hval := (congrArg Fin.val h2).trans hp
            simp only [spokeNode_val] at hval
            omega
    have hdisj : Disjoint R_zero R_pos := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      omega
    have hunion_eq : R_zero ∪ R_pos = Finset.univ.filter fun r : Fin w ↦ base r = v₀ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, R_zero, R_pos]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.eq_zero_or_pos (spokeLen r) with h0 | hp
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, hp⟩
    have hE₀_card : E₀.card = T₀.edgeDeg v₀ := by simp [E₀, CheckTree.edgeDeg_eq]
    have hEsp_card : E_spoke.card ≤ R_pos.card :=
      Finset.card_image_le.trans (by rw [Finset.card_attach])
    have hbase_v := hbase v₀
    rw [← hunion_eq, Finset.card_union_of_disjoint hdisj] at hbase_v
    have hdeg_le : (attachSpokes T₀ w base spokeLen).edgeDeg v ≤ E₀.card + E_spoke.card := by
      rw [CheckTree.edgeDeg_eq]
      exact (Finset.card_le_card hedges_sub).trans (Finset.card_union_le _ _)
    have hport_le : (Finset.univ.filter fun r : Fin w ↦ spokeTip T₀ base spokeLen r = v).card ≤
        R_zero.card := Finset.card_le_card hports_sub
    omega
  · -- Case 2: `v` is a spoke node `spokeNode r₁ t₁`.
    let idx : Fin (∑ r : Fin w, spokeLen r) := ⟨v.val - (T₀.numAnc + 1), by
      have := v.isLt; have := numAnc_attachSpokes T₀ w base spokeLen; omega⟩
    rcases hrt : (prefixEquiv spokeLen).symm idx with ⟨r₁, t₁⟩
    have hrt_eq : prefixEquiv spokeLen ⟨r₁, t₁⟩ = idx := by
      rw [← hrt, Equiv.apply_symm_apply]
    have hv_eq : v = spokeNode T₀ base spokeLen r₁ t₁ := by
      ext; simp only [spokeNode_val, hrt_eq, idx]; omega
    let ePar : Fin T.numAnc := ⟨v.val - 1, by
      have := v.isLt; dsimp [T] at this ⊢; omega⟩
    by_cases hlast : t₁.val + 1 = spokeLen r₁
    · -- Tip node: `portDeg ≤ 1`, `edgeDeg ≤ 1` (only `ePar`).
      have hport_sub : (Finset.univ.filter fun r : Fin w ↦ spokeTip T₀ base spokeLen r = v) ⊆
          {r₁} := by
        intro r hr
        have htip := (Finset.mem_filter.mp hr).2
        by_cases h0 : spokeLen r = 0
        · exfalso
          have hval := (spokeTip_of_eq_zero T₀ base spokeLen r h0).symm.trans
            (congrArg Fin.val htip)
          have := (base r).isLt; omega
        · rw [spokeTip_of_ne_zero T₀ base spokeLen r h0, hv_eq] at htip
          have heq_idx : prefixEquiv spokeLen ⟨r, ⟨spokeLen r - 1, by omega⟩⟩ =
              prefixEquiv spokeLen ⟨r₁, t₁⟩ := by
            ext; have hval := congrArg Fin.val htip
            simp only [spokeNode_val] at hval; omega
          have heq_sig := (prefixEquiv spokeLen).injective heq_idx
          rw [Finset.mem_singleton]
          exact congrArg Sigma.fst heq_sig
      have hedge_sub : (Finset.univ.filter fun e : Fin T.numAnc ↦ T.incident v e) ⊆ {ePar} := by
        intro e he
        have hinc := (CheckTree.incident_iff ..).mp (Finset.mem_filter.mp he).2
        rw [Finset.mem_singleton]
        rcases hinc with h1 | h2
        · ext; have := congrArg Fin.val h1; simp only [Fin.val_succ] at this
          dsimp [ePar]; omega
        · exfalso
          by_cases he₀ : e.val < T₀.numAnc
          · have hp := parent_attachSpokes_base T₀ base spokeLen ⟨e.val + 1, by omega⟩
            have heq : (⟨e.val + 1, by omega⟩ : Fin (T.numAnc + 1)) = e.succ := Fin.ext rfl
            rw [heq] at hp
            have hval := (congrArg Fin.val h2).trans hp
            have := (T₀.parent ⟨e.val + 1, by omega⟩).isLt; omega
          · let idx' : Fin (∑ r : Fin w, spokeLen r) := ⟨e.val - T₀.numAnc, by
              have := e.isLt; omega⟩
            rcases hrt' : (prefixEquiv spokeLen).symm idx' with ⟨r₂, t₂⟩
            have hrt'_eq : prefixEquiv spokeLen ⟨r₂, t₂⟩ = idx' := by
              rw [← hrt', Equiv.apply_symm_apply]
            have he_succ : e.succ = spokeNode T₀ base spokeLen r₂ t₂ := by
              ext; simp only [spokeNode_val, hrt'_eq, idx', Fin.val_succ]; omega
            rw [he_succ] at h2
            by_cases ht0 : t₂.val = 0
            · have hpos : 0 < spokeLen r₂ := by have := t₂.isLt; omega
              have hrt2 : t₂ = ⟨0, hpos⟩ := Fin.ext ht0
              rw [hrt2] at h2
              have hp := parent_attachSpokes_spoke_zero T₀ base spokeLen r₂ hpos
              have hval := (congrArg Fin.val h2).trans hp
              have := (base r₂).isLt; omega
            · have hp := parent_attachSpokes_spoke_succ T₀ base spokeLen r₂ t₂ ht0
              have hval := (congrArg Fin.val h2).trans hp
              rw [hv_eq] at hval
              simp only [spokeNode_val] at hval
              have heq_idx : prefixEquiv spokeLen ⟨r₁, t₁⟩ =
                  prefixEquiv spokeLen ⟨r₂, ⟨t₂.val - 1, by omega⟩⟩ :=
                Fin.ext (by omega)
              have heq_sig := (prefixEquiv spokeLen).injective heq_idx
              obtain ⟨hr_eq, ht_heq⟩ := Sigma.mk.inj_iff.mp heq_sig
              subst hr_eq
              have ht_val := congrArg Fin.val (eq_of_heq ht_heq)
              dsimp only at ht_val
              have := t₂.isLt; omega
      have hc1 : (Finset.univ.filter fun r : Fin w ↦ spokeTip T₀ base spokeLen r = v).card ≤ 1 :=
        (Finset.card_le_card hport_sub).trans (by simp)
      have hc2 : (attachSpokes T₀ w base spokeLen).edgeDeg v ≤ 1 := by
        rw [CheckTree.edgeDeg_eq]
        exact (Finset.card_le_card hedge_sub).trans (by simp)
      omega
    · -- Interior spoke node (`t₁.val + 1 < spokeLen r₁`): `portDeg = 0`, `edgeDeg ≤ 2`.
      have hport_empty :
          (Finset.univ.filter fun r : Fin w ↦ spokeTip T₀ base spokeLen r = v) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun r _ htip ↦ ?_
        by_cases h0 : spokeLen r = 0
        · have hval := (spokeTip_of_eq_zero T₀ base spokeLen r h0).symm.trans
            (congrArg Fin.val htip)
          have := (base r).isLt; omega
        · rw [spokeTip_of_ne_zero T₀ base spokeLen r h0, hv_eq] at htip
          have heq_idx : prefixEquiv spokeLen ⟨r, ⟨spokeLen r - 1, by omega⟩⟩ =
              prefixEquiv spokeLen ⟨r₁, t₁⟩ := by
            ext; have hval := congrArg Fin.val htip
            simp only [spokeNode_val] at hval; omega
          have heq_sig := (prefixEquiv spokeLen).injective heq_idx
          obtain ⟨hr_eq, ht_heq⟩ := Sigma.mk.inj_iff.mp heq_sig
          subst hr_eq
          have ht_val := congrArg Fin.val (eq_of_heq ht_heq)
          dsimp only at ht_val; omega
      have hnext_lt : v.val < T.numAnc := by
        have hlt_t : t₁.val + 1 < spokeLen r₁ := by have := t₁.isLt; omega
        have hlt_tot := prefixOffset_add_lt spokeLen r₁ ⟨t₁.val + 1, hlt_t⟩
        dsimp only at hlt_tot
        have hv_val : v.val = T₀.numAnc + 1 + prefixOffset spokeLen r₁.val + t₁.val := by
          rw [hv_eq]; simp only [spokeNode_val, prefixEquiv_apply_val]; omega
        omega
      let eChild : Fin T.numAnc := ⟨v.val, hnext_lt⟩
      have hedge_sub : (Finset.univ.filter fun e : Fin T.numAnc ↦ T.incident v e) ⊆
          {ePar, eChild} := by
        intro e he
        have hinc := (CheckTree.incident_iff ..).mp (Finset.mem_filter.mp he).2
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hinc with h1 | h2
        · left; ext; have := congrArg Fin.val h1; simp only [Fin.val_succ] at this
          dsimp [ePar]; omega
        · right
          by_cases he₀ : e.val < T₀.numAnc
          · exfalso
            have hp := parent_attachSpokes_base T₀ base spokeLen ⟨e.val + 1, by omega⟩
            have heq : (⟨e.val + 1, by omega⟩ : Fin (T.numAnc + 1)) = e.succ := Fin.ext rfl
            rw [heq] at hp
            have hval := (congrArg Fin.val h2).trans hp
            have := (T₀.parent ⟨e.val + 1, by omega⟩).isLt; omega
          · let idx' : Fin (∑ r : Fin w, spokeLen r) := ⟨e.val - T₀.numAnc, by
              have := e.isLt; omega⟩
            rcases hrt' : (prefixEquiv spokeLen).symm idx' with ⟨r₂, t₂⟩
            have hrt'_eq : prefixEquiv spokeLen ⟨r₂, t₂⟩ = idx' := by
              rw [← hrt', Equiv.apply_symm_apply]
            have he_succ : e.succ = spokeNode T₀ base spokeLen r₂ t₂ := by
              ext; simp only [spokeNode_val, hrt'_eq, idx', Fin.val_succ]; omega
            rw [he_succ] at h2
            by_cases ht0 : t₂.val = 0
            · exfalso
              have hpos : 0 < spokeLen r₂ := by have := t₂.isLt; omega
              have hrt2 : t₂ = ⟨0, hpos⟩ := Fin.ext ht0
              rw [hrt2] at h2
              have hp := parent_attachSpokes_spoke_zero T₀ base spokeLen r₂ hpos
              have hval := (congrArg Fin.val h2).trans hp
              have := (base r₂).isLt; omega
            · have hp := parent_attachSpokes_spoke_succ T₀ base spokeLen r₂ t₂ ht0
              have hval := (congrArg Fin.val h2).trans hp
              ext; dsimp [eChild]
              have h1 : (spokeNode T₀ base spokeLen r₂ ⟨t₂.val - 1, by omega⟩).val = e.val := by
                have hv_e : (spokeNode T₀ base spokeLen r₂ t₂).val = e.val + 1 :=
                  (congrArg Fin.val he_succ).symm
                simp only [spokeNode_val, prefixEquiv_apply_val] at hv_e ⊢; omega
              omega
      rw [hport_empty, Finset.card_empty, zero_add, CheckTree.edgeDeg_eq]
      exact (Finset.card_le_card hedge_sub).trans (Finset.card_le_two.trans (by omega))

/-! ### 3. Section 2.5: Weight and degree reduction (`thm:WeightReduction`) -/

section WeightReduction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Canonical enumeration of checks acting with Pauli `p` on qubit `q`. -/
def pauliCheckEquiv (C : PresentedStabilizerCode ι κ) (q : ι) (p : NonTrivPauli) :
    {s : κ // C.pauliAt q s = some p} ≃ Fin (C.qubitPauliDegree q p) :=
  ((Equiv.subtypeEquivRight fun s ↦ by simp [Finset.mem_filter]).trans
    (Finset.equivFin (Finset.univ.filter fun s : κ ↦ C.pauliAt q s = some p))).trans
    (Equiv.cast (by rw [PresentedStabilizerCode.qubitPauliDegree_eq]))

omit [DecidableEq κ] in
/-- Canonical enumeration of qubits in the support of check `s`. -/
def checkSuppEquiv (C : PresentedStabilizerCode ι κ) (s : κ) :
    {q : ι // q ∈ (C.check s).support} ≃ Fin (C.check s).weight :=
  (Finset.equivFin (C.check s).support).trans (Equiv.cast (by rw [PauliOp.weight_def]))

omit [DecidableEq κ] in
/-- Minimal-overhead weight- and degree-reduction wire code specification (Section 2.5). -/
def weightReductionSpec (C : PresentedStabilizerCode ι κ) : WireCodeSpec C where
  copyLen q p := C.qubitPauliDegree q p
  attachIdx s q p h := pauliCheckEquiv C q p ⟨s, h⟩
  tree s := pathTree ((C.check s).weight - 3)
  portNode s q h := trivPortNode (C.check s).weight (checkSuppEquiv C s ⟨q, h⟩)

omit [DecidableEq κ] in
theorem attachInjective_weightReduction (C : PresentedStabilizerCode ι κ) :
    (weightReductionSpec C).AttachInjective := by
  rw [WireCodeSpec.attachInjective_iff]
  intro q p s₁ s₂ h₁ h₂ heq
  have hsub := (pauliCheckEquiv C q p).injective heq
  exact congrArg Subtype.val hsub

theorem hasMaxWeight_weightReduction (C : PresentedStabilizerCode ι κ) :
    (weightReductionSpec C).toPresentedSubsystemCode.HasMaxWeight 3 := by
  classical
  refine (weightReductionSpec C).hasMaxWeight_three fun s v ↦ ?_
  change (weightReductionSpec C).portDeg s v + (pathTree ((C.check s).weight - 3)).edgeDeg v ≤ 3
  have hport_eq : (weightReductionSpec C).portDeg s v =
      (Finset.univ.filter fun r : Fin (C.check s).weight ↦
        trivPortNode (C.check s).weight r = v).card := by
    rw [WireCodeSpec.portDeg_eq]
    refine Finset.card_bij
      (fun q hq ↦ checkSuppEquiv C s ⟨q, (Finset.mem_filter.mp hq).2.1⟩) ?_ ?_ ?_
    · intro q hq
      obtain ⟨_, hv⟩ := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · intro q₁ _ q₂ _ h
      exact congrArg Subtype.val ((checkSuppEquiv C s).injective h)
    · intro r hr
      let qh := (checkSuppEquiv C s).symm r
      refine ⟨qh.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, qh.2, ?_⟩, ?_⟩
      · change trivPortNode (C.check s).weight (checkSuppEquiv C s qh) = v
        rw [Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hr).2
      · exact Equiv.apply_symm_apply _ _
  rw [hport_eq]
  convert card_trivPortNode_add_edgeDeg_le_three (C.check s).weight v

theorem hasMaxMultiQubitDegree_weightReduction (C : PresentedStabilizerCode ι κ) :
    (weightReductionSpec C).toPresentedSubsystemCode.HasMaxMultiQubitDegree 3 :=
  (weightReductionSpec C).hasMaxMultiQubitDegree_three (attachInjective_weightReduction C)

omit [DecidableEq κ] in
theorem card_wireQubit_weightReduction_le (C : PresentedStabilizerCode ι κ) {δ : ℕ}
    (hδ : C.HasMaxDegree δ) :
    Fintype.card (WireQubit (weightReductionSpec C)) ≤ (2 * δ + 1) * Fintype.card ι := by
  rw [WireCodeSpec.card_wireQubit]
  have hcopy : (∑ q : ι, ∑ p : NonTrivPauli, (weightReductionSpec C).copyLen q p) ≤
      δ * Fintype.card ι := by
    calc (∑ q : ι, ∑ p : NonTrivPauli, C.qubitPauliDegree q p)
      _ = ∑ q : ι, C.qubitDegree q := Finset.sum_congr rfl fun q _ ↦ C.sum_qubitPauliDegree q
      _ ≤ ∑ _q : ι, δ := Finset.sum_le_sum fun q _ ↦ hδ.degree_le q
      _ = δ * Fintype.card ι := by simp [mul_comm]
  have hanc : (∑ s : κ, ((weightReductionSpec C).tree s).numAnc) ≤ δ * Fintype.card ι := by
    calc (∑ s : κ, ((C.check s).weight - 3))
      _ ≤ ∑ s : κ, (C.check s).weight := Finset.sum_le_sum fun s _ ↦ Nat.sub_le _ _
      _ = ∑ q : ι, C.qubitDegree q := C.sum_check_weight_eq_sum_qubitDegree
      _ ≤ ∑ _q : ι, δ := Finset.sum_le_sum fun q _ ↦ hδ.degree_le q
      _ = δ * Fintype.card ι := by simp [mul_comm]
  have hlin : Fintype.card ι + δ * Fintype.card ι + δ * Fintype.card ι =
      (2 * δ + 1) * Fintype.card ι := by ring
  omega

/-- **Theorem `thm:WeightReduction`** (`main.tex`:814–828): applying the wire code weight- and
degree-reduction construction to any `[[n, k, d]]` stabilizer code with max check weight `ω ≥ 1`
and max qubit degree `δ` yields a weight-3, multi-qubit-degree-3 subsystem code with:
1. $n_{\mathrm{wire}} \le (2\delta + 1) n$ physical qubits ($O(\delta n)$),
2. $k_{\mathrm{wire}} = k$ logical qubits,
3. $d_{\mathrm{in}} \le \omega \, d_{\mathrm{wire}}$ (hence
   $d_{\mathrm{wire}} \ge d_{\mathrm{in}} / \omega$),
4. maximum check weight at most $3$ and maximum multi-qubit degree at most $3$. -/
theorem wire_code_weight_reduction (C : PresentedStabilizerCode ι κ) {ω δ : ℕ}
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ) :
    let spec := weightReductionSpec C
    let W := spec.toPresentedSubsystemCode
    Fintype.card (WireQubit spec) ≤ (2 * δ + 1) * Fintype.card ι ∧
    W.toSubsystemCode.numLogicalQubits = C.toStabilizerCode.numLogicalQubits ∧
    C.toStabilizerCode.minDist ≤ ω * W.toSubsystemCode.minDist ∧
    W.HasMaxWeight 3 ∧
    W.HasMaxMultiQubitDegree 3 :=
  ⟨card_wireQubit_weightReduction_le C hδ,
   (weightReductionSpec C).numLogicalQubits_wireCode,
   (weightReductionSpec C).minDist_wireCode_ge hω hω1,
   hasMaxWeight_weightReduction C,
   hasMaxMultiQubitDegree_weightReduction C⟩

end WeightReduction

end Papers.arxiv_2410_10194

end
