module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.UnifiedCycleSpectrum

/-!
# Unified Spectrum of Unified Cycles (Section 7: Theorem 7.1 and Corollary 7.1)

Formalizes Section 7 of R. Vishnupriya and R. Rajkumar, "New matrices for spectral hypergraph
theory, I" (`arXiv:2411.07214v1`):
- Graph cycle baseline `unifiedSpectrum_ofSimpleGraph_cycleGraph` (`Part1.tex:599-600`).
- Structured `UnifiedCycle H`, `isSimple_of_unifiedCycle`, `IsUnifiedCycle.isSimple`, and
  `nonempty_unifiedCycle_iff_isUnifiedCycle`.
- Counting parameters `cycleK2StepCount` (`cycleK2StepCount_eq_p_piecewise`), `cycleK2Count`,
  `cycleP3Count` (`two_mul_cycleP3Count_eq`), and `assocGraph_unifiedCycle_iso`.
- Theorem 7.1 (`unifiedCharpoly_unifiedCycle`, `unifiedSpectrum_unifiedCycle`, explicit
  multiplicities `(i)-(iii)`), Corollary 7.1 (`unifiedCharpoly_uniform_unifiedCycle`,
  `unifiedSpectrum_uniform_unifiedCycle`), and the `n = 3, r = 2` witness `nonGraphCycleWitness`.

All results are proved in Lean with standard axioms.

## Source correspondence & errata
- `Part1.tex` (`arXiv:2411.07214v1`), Section 7 (lines 599--687).
- **Theorem 7.1 (`Part1.tex:603-618`)**: the hypotheses `|S_i| > 1`, `|S_{i-1}|, |S_i| > 1` in (ii),
  and `∑ |τ(e)| ≠ n + t₁` in (iii) are redundant once multiplicities may vanish (`t₁ = 0` or
  `t₂ = 0`); factorization holds unconditionally with total multiplicity given by the sum across
  blocks (e.g., `-1` has multiplicity `2 + 6 = 8` on `nonGraphCycleWitness`).
-/

public section

open scoped Finset BigOperators Polynomial Matrix

namespace Papers.arxiv_2411_07214

/-! ### 1. Graph Cycle Baseline (`Part1.tex`, lines 599--600) -/

section CycleGraphBaseline

/-- For `3 ≤ n`, the unified spectrum of the cycle graph `ofSimpleGraph (SimpleGraph.cycleGraph n)`
consists of `2 * Real.cos (2 * Real.pi * k / n)` for `k ∈ Finset.Icc 1 n` (`Part1.tex`, lines
599--600). -/
theorem unifiedSpectrum_ofSimpleGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    unifiedSpectrum (ofSimpleGraph (SimpleGraph.cycleGraph n)) =
      Multiset.map (fun k : ℕ ↦ 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))
        (Finset.Icc 1 n).val := by
  rw [← roots_unifiedCharpoly_eq_unifiedSpectrum, unifiedCharpoly_ofSimpleGraph ℝ]
  rw [Subsingleton.elim (Classical.decEq (Fin n)) inferInstance]
  exact roots_charpoly_cycleGraph_eq_map_Icc hn

end CycleGraphBaseline

/-! ### 2. Structured Unified Cycles and Equivalence with `IsUnifiedCycle` -/

section UnifiedCycleStructure

/-- Structured representation of a unified cycle `S₀, S₁, ..., S_{n-1}, Sₙ (= S₀)` of length
`n ≥ 3`, with `edges i` joining `parts ⟨(i + n - 1) % n, _⟩` and `parts i`. -/
structure UnifiedCycle {V E : Type*} (H : MultiHypergraph V E) where
  /-- Length `n ≥ 3` of the unified cycle. -/
  n : ℕ
  /-- Minimum cycle length `3 ≤ n`. -/
  three_le_n : 3 ≤ n
  /-- Pairwise disjoint nonempty vertex parts `S₀, ..., S_{n-1}`. -/
  parts : Fin n → Finset V
  /-- Every part `parts i` is nonempty. -/
  parts_nonempty : ∀ i : Fin n, (parts i).Nonempty
  /-- Distinct parts are pairwise disjoint. -/
  parts_pairwise_disjoint : Pairwise fun i j ↦ Disjoint (parts i) (parts j)
  /-- Cyclic enumeration of all active edges of `H`. -/
  edges : Fin n → E
  /-- Distinct indices map to distinct hyperedges. -/
  edges_injective : Function.Injective edges
  /-- Every `edges i` is an active edge of `H`. -/
  edges_mem : ∀ i : Fin n, edges i ∈ H.edges
  /-- Every active edge of `H` occurs as `edges i`. -/
  edges_cover : ∀ e ∈ H.edges, ∃ i : Fin n, edges i = e
  /-- Edge `edges i` has incidence set `S_{i-1} ∪ S_i` (cyclically modulo `n`). -/
  inc_edges : ∀ i : Fin n,
    H.inc (edges i) =
      let _ := Classical.decEq V
      parts ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩ ∪ parts i
  /-- Every vertex of `H` belongs to some active edge. -/
  verts_covered : ∀ v ∈ H.verts, ∃ e ∈ H.edges, v ∈ H.inc e

variable {V E : Type*} {H : MultiHypergraph V E}

private lemma mod_pred_eq_ite {n a : ℕ} (hn : 1 ≤ n) (ha : a < n) :
    (a + n - 1) % n = if a = 0 then n - 1 else a - 1 := by
  split_ifs with h
  · rw [h, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show a + n - 1 = n + (a - 1) by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)

private lemma mod_succ_eq_ite {n a : ℕ} (ha : a < n) :
    (a + 1) % n = if a + 1 = n then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private def cycPrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

private def cycNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private lemma cycPrev_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycPrev hn i).val = if i.val = 0 then n - 1 else i.val - 1 :=
  mod_pred_eq_ite (by omega) i.isLt

private lemma cycNext_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycNext hn i).val = if i.val + 1 = n then 0 else i.val + 1 :=
  mod_succ_eq_ite i.isLt

private lemma cycPrev_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycPrev hn i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [cycPrev_val] at hv
  have := i.isLt; split_ifs at hv <;> omega

private lemma cycNext_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycNext hn i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [cycNext_val] at hv
  have := i.isLt; split_ifs at hv <;> omega

private lemma cycPrev_ne_cycNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycPrev hn i ≠ cycNext hn i := by
  intro h; have hv := congrArg Fin.val h; rw [cycPrev_val, cycNext_val] at hv
  have := i.isLt; split_ifs at hv <;> omega

private lemma cycNext_cycPrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycNext hn (cycPrev hn i) = i := by
  ext; have := i.isLt
  by_cases h0 : i.val = 0
  · simp [cycNext_val, cycPrev_val, h0, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · have hlt : i.val - 1 + 1 ≠ n := by omega
    simp [cycNext_val, cycPrev_val, h0, hlt]; omega

private lemma cycPrev_cycNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycPrev hn (cycNext hn i) = i := by
  ext; have := i.isLt
  by_cases h1 : i.val + 1 = n
  · simp [cycPrev_val, cycNext_val, h1]; omega
  · simp [cycPrev_val, cycNext_val, h1]

private lemma cycPrev_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (cycPrev hn) :=
  fun _ _ h ↦ by simpa [cycNext_cycPrev] using congrArg (cycNext hn) h

private lemma cycPrev_surjective {n : ℕ} (hn : 3 ≤ n) : Function.Surjective (cycPrev hn) :=
  fun i ↦ ⟨cycNext hn i, cycPrev_cycNext hn i⟩

private lemma cycInc (C : UnifiedCycle H) [DecidableEq V] (i : Fin C.n) :
    H.inc (C.edges i) = C.parts (cycPrev C.three_le_n i) ∪ C.parts i := by
  have h := C.inc_edges i; rwa [Subsingleton.elim (Classical.decEq V) inferInstance] at h

private lemma subset_parts_union_imp (C : UnifiedCycle H) [DecidableEq V] {S : Finset V}
    (hSne : S.Nonempty) {j a b : Fin C.n} (hSj : S ⊆ C.parts j)
    (hSub : S ⊆ C.parts a ∪ C.parts b) : j = a ∨ j = b := by
  obtain ⟨x, hx⟩ := hSne
  rcases Finset.mem_union.mp (hSub hx) with hxa | hxb
  · left; by_contra hne; exact Finset.disjoint_left.mp (C.parts_pairwise_disjoint hne) (hSj hx) hxa
  · right; by_contra hne; exact Finset.disjoint_left.mp (C.parts_pairwise_disjoint hne) (hSj hx) hxb

private lemma cyc_pair_sub_imp {n : ℕ} (hn : 3 ≤ n) {i m : Fin n}
    (h1 : cycPrev hn i = cycPrev hn m ∨ cycPrev hn i = m)
    (h2 : i = cycPrev hn m ∨ i = m) : i = m := by
  rcases h2 with rfl | rfl
  · exfalso; have hm := m.isLt; have hp := (cycPrev hn m).isLt
    rcases h1 with h | h <;> have hv := congrArg Fin.val h <;>
      simp only [cycPrev_val] at hv <;> split_ifs at hv <;> omega
  · rfl

private lemma cycleGraph_adj_cycNext {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj j (cycNext hn j) := by
  rw [SimpleGraph.cycleGraph_adj']
  right; rw [Fin.val_sub, cycNext_val]; have hj := j.isLt
  split_ifs with h
  · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show n - j.val + (j.val + 1) = n + 1 by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_adj_cycPrev {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj j (cycPrev hn j) := by
  simpa [cycNext_cycPrev] using (cycleGraph_adj_cycNext hn (cycPrev hn j)).symm

private lemma eq_cycNext_or_cycPrev_of_cycleGraph_adj {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (h : (SimpleGraph.cycleGraph n).Adj u v) : u = cycNext hn v ∨ v = cycNext hn u := by
  rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub] at h
  have hu := u.isLt; have hv := v.isLt
  rcases h with huv | hvu
  · left; ext; rw [cycNext_val]
    by_cases hlt : v.val ≤ u.val
    · rw [show n - v.val + u.val = n + (u.val - v.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at huv; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)] at huv; split_ifs <;> omega
  · right; ext; rw [cycNext_val]
    by_cases hlt : u.val ≤ v.val
    · rw [show n - u.val + v.val = n + (v.val - u.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at hvu; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hvu; split_ifs <;> omega

/-- Every multi-hypergraph admitting a `UnifiedCycle` is simple (`IsLoopless` and
`HasNoMultipleEdges`). -/
theorem isSimple_of_unifiedCycle (C : UnifiedCycle H) : IsSimple H := by
  classical
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := C.edges_cover e he
    rw [cycInc, Finset.card_union_of_disjoint
      (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i))]
    exact Nat.add_le_add (Finset.card_pos.mpr (C.parts_nonempty _))
      (Finset.card_pos.mpr (C.parts_nonempty i))
  · obtain ⟨i₁, rfl⟩ := C.edges_cover e₁ he₁; obtain ⟨i₂, rfl⟩ := C.edges_cover e₂ he₂
    have h1 := subset_parts_union_imp C (C.parts_nonempty (cycPrev C.three_le_n i₁)) le_rfl (by
      rw [← cycInc C i₂, ← heq, cycInc C i₁]; exact Finset.subset_union_left)
    have h2 := subset_parts_union_imp C (C.parts_nonempty i₁) le_rfl (by
      rw [← cycInc C i₂, ← heq, cycInc C i₁]; exact Finset.subset_union_right)
    rw [cyc_pair_sub_imp C.three_le_n h1 h2]

private lemma mem_unifiedIndex_of_unifiedCycle (C : UnifiedCycle H) (i : Fin C.n) :
    C.parts i ∈ unifiedIndex H := by
  classical
  refine mem_unifiedIndex_iff.mpr (Or.inr ⟨C.edges i, C.edges_mem i, C.parts_nonempty i, ?_⟩)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨(cycInc C i) ▸ Finset.subset_union_right, fun heq ↦ ?_⟩
  obtain ⟨x, hx⟩ := C.parts_nonempty (cycPrev C.three_le_n i)
  exact Finset.disjoint_left.mp (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i)) hx
    (heq ▸ (cycInc C i) ▸ Finset.subset_union_left hx)

private def cycPartIdx (C : UnifiedCycle H) (k : ℕ) : unifiedIndex H :=
  have := C.three_le_n
  ⟨C.parts ⟨k % C.n, Nat.mod_lt _ (by omega)⟩, mem_unifiedIndex_of_unifiedCycle C _⟩

private lemma cycPartIdx_eq_of_mod_eq (C : UnifiedCycle H) {a b : ℕ}
    (h : a % C.n = b % C.n) : cycPartIdx C a = cycPartIdx C b :=
  Subtype.ext (congrArg C.parts (Fin.ext h))

private def cycCastWalk {A A' B B' : unifiedIndex H} (hA : A = A') (hB : B = B')
    (w : ExactWalk H A B) : ExactWalk H A' B' := hA ▸ hB ▸ w

private lemma cycCastWalk_parts {A A' B B' : unifiedIndex H} (hA : A = A') (hB : B = B')
    (w : ExactWalk H A B) : (cycCastWalk hA hB w).parts = w.parts := by subst hA hB; rfl

private lemma cycCastWalk_edgeList {A A' B B' : unifiedIndex H} (hA : A = A') (hB : B = B')
    (w : ExactWalk H A B) : (cycCastWalk hA hB w).edgeList = w.edgeList := by subst hA hB; rfl

private def cycWalkAux (C : UnifiedCycle H) :
    ∀ (m : ℕ), m ≤ C.n → ExactWalk H (cycPartIdx C (C.n - m)) (cycPartIdx C C.n)
  | 0, _ =>
    cycCastWalk (cycPartIdx_eq_of_mod_eq C (by rw [Nat.sub_zero])) rfl ExactWalk.nil
  | m + 1, hm => by
    classical
    have hn := C.three_le_n; let k := C.n - (m + 1)
    let i : Fin C.n := ⟨(k + 1) % C.n, Nat.mod_lt _ (by omega)⟩
    have hi_val : i.val = if m = 0 then 0 else C.n - m := by
      dsimp [i, k]; rw [mod_succ_eq_ite (by omega)]; split_ifs with h1 h2 <;> omega
    have hdisj : Disjoint (cycPartIdx C k).1 (cycPartIdx C (C.n - m)).1 := by
      dsimp [cycPartIdx]
      exact C.parts_pairwise_disjoint fun heq ↦ by
        have hv := congrArg Fin.val heq; simp only at hv
        rw [Nat.mod_eq_of_lt (by omega : k < C.n)] at hv
        by_cases hm0 : m = 0
        · subst hm0; simp at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : C.n - m < C.n)] at hv; omega
    have hunion : (let _ := Classical.decEq V
        (cycPartIdx C k).1 ∪ (cycPartIdx C (C.n - m)).1) = H.inc (C.edges i) := by
      rw [Subsingleton.elim (Classical.decEq V) inferInstance, cycInc]; dsimp [cycPartIdx]
      have h1 : (⟨k % C.n, Nat.mod_lt _ (by omega)⟩ : Fin C.n) = cycPrev hn i := by
        ext; simp only; rw [cycPrev_val, hi_val, Nat.mod_eq_of_lt (by omega : k < C.n)]
        split_ifs <;> omega
      have h2 : (⟨(C.n - m) % C.n, Nat.mod_lt _ (by omega)⟩ : Fin C.n) = i := by
        ext; simp only; rw [hi_val]; split_ifs with hm0
        · subst hm0; simp
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
    exact ExactWalk.cons (C.edges i) (C.edges_mem i) hdisj hunion (cycWalkAux C m (by omega))

private lemma cycWalkAux_parts (C : UnifiedCycle H) :
    ∀ (m : ℕ) (hm : m ≤ C.n),
      (cycWalkAux C m hm).parts =
        List.ofFn fun j : Fin (m + 1) ↦ cycPartIdx C (C.n - m + j.val)
  | 0, hm => by
    rw [cycWalkAux, cycCastWalk_parts, ExactWalk.parts_nil, List.ofFn_succ, List.ofFn_zero]; simp
  | m + 1, hm => by
    rw [cycWalkAux, ExactWalk.parts_cons, cycWalkAux_parts C m (by omega)]
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    cases j with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn]
      exact cycPartIdx_eq_of_mod_eq C (congrArg (· % C.n) (by omega))

private lemma cycWalkAux_edgeList (C : UnifiedCycle H) :
    ∀ (m : ℕ) (hm : m ≤ C.n),
      (cycWalkAux C m hm).edgeList =
        List.ofFn fun j : Fin m ↦
          C.edges ⟨(C.n - m + j.val + 1) % C.n, Nat.mod_lt _ (by have := C.three_le_n; omega)⟩
  | 0, hm => by rw [cycWalkAux, cycCastWalk_edgeList, ExactWalk.edgeList_nil, List.ofFn_zero]
  | m + 1, hm => by
    rw [cycWalkAux, ExactWalk.edgeList_cons, cycWalkAux_edgeList C m (by omega), List.ofFn_succ]
    congr 1; refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_ofFn, Fin.val_succ]
    exact congrArg C.edges (Fin.ext (congrArg (· % C.n) (by omega)))

private lemma isUnifiedCycle_of_unifiedCycle (C : UnifiedCycle H) : IsUnifiedCycle H := by
  classical
  have hn := C.three_le_n
  let w : ExactWalk H (cycPartIdx C 0) (cycPartIdx C 0) :=
    cycCastWalk (cycPartIdx_eq_of_mod_eq C (by rw [Nat.sub_self]))
      (cycPartIdx_eq_of_mod_eq C (Nat.mod_self C.n)) (cycWalkAux C C.n le_rfl)
  have hparts : w.parts = List.ofFn fun j : Fin (C.n + 1) ↦ cycPartIdx C j.val := by
    rw [cycCastWalk_parts, cycWalkAux_parts]; simp
  have htail : w.parts.tail = List.ofFn fun j : Fin C.n ↦ cycPartIdx C (j.val + 1) := by
    rw [hparts, List.ofFn_succ, List.tail_cons]
    refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
    simp only [List.getElem_ofFn, Fin.val_succ]
  have hedges : w.edgeList =
      List.ofFn fun j : Fin C.n ↦ C.edges ⟨(j.val + 1) % C.n, Nat.mod_lt _ (by omega)⟩ := by
    rw [cycCastWalk_edgeList, cycWalkAux_edgeList]; simp
  have hpw : w.parts.tail.Pairwise (fun A B ↦ Disjoint A.1 B.1) := by
    rw [htail, List.pairwise_iff_getElem]; intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb; simp only [List.getElem_ofFn, cycPartIdx]
    exact C.parts_pairwise_disjoint fun heq ↦ by
      have hv := congrArg Fin.val heq; simp only at hv
      rw [mod_succ_eq_ite ha, mod_succ_eq_ite hb] at hv; split_ifs at hv <;> omega
  have hnd_tail : w.parts.tail.Nodup := by
    rw [htail, List.nodup_iff_injective_getElem]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a < C.n := by simpa using ha
    have hb' : b < C.n := by simpa using hb
    by_contra hne
    have hlt : a < b ∨ b < a := lt_or_gt_of_ne fun h ↦ hne (Fin.ext h)
    have hdisj : Disjoint (cycPartIdx C (a + 1)).1 (cycPartIdx C (b + 1)).1 := by
      rcases hlt with h1 | h1
      · simpa [htail] using List.pairwise_iff_getElem.mp hpw a b (by rw [htail]; simpa using ha')
          (by rw [htail]; simpa using hb') h1
      · simpa [htail] using (List.pairwise_iff_getElem.mp hpw b a (by rw [htail]; simpa using hb')
          (by rw [htail]; simpa using ha') h1).symm
    simp only [List.getElem_ofFn] at heq
    obtain ⟨x, hx⟩ := nonempty_of_mem_unifiedIndex (cycPartIdx C (b + 1)).2
    exact Finset.disjoint_left.mp hdisj (heq ▸ hx) hx
  have hnd_e : w.edgeList.Nodup := by
    rw [hedges, List.nodup_iff_injective_getElem]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a < C.n := by simpa using ha
    have hb' : b < C.n := by simpa using hb
    simp only [List.getElem_ofFn] at heq
    have hv := congrArg Fin.val (C.edges_injective heq); simp only at hv
    rw [mod_succ_eq_ite ha', mod_succ_eq_ite hb'] at hv
    ext; dsimp only; split_ifs at hv <;> omega
  have hcov_e : ∀ e, e ∈ w.edgeList ↔ e ∈ H.edges := by
    intro e; rw [hedges, List.mem_ofFn]; constructor
    · rintro ⟨j, rfl⟩; exact C.edges_mem _
    · intro he; obtain ⟨i, rfl⟩ := C.edges_cover e he; refine ⟨cycPrev hn i, congrArg C.edges ?_⟩
      ext; by_cases h0 : i.val = 0
      · simp [cycPrev_val, h0, Nat.sub_add_cancel (by omega : 1 ≤ C.n)]
      · have := i.isLt
        simp [cycPrev_val, h0, Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt this]
  refine ⟨cycPartIdx C 0, w,
    ExactWalk.isExactCycle_iff_three_le_length_and_nodup_tail.mpr ⟨?_, hnd_tail⟩,
    hpw, hnd_e, hcov_e, C.verts_covered⟩
  rw [← w.length_edgeList, hedges, List.length_ofFn]; exact hn

/-- Every `IsUnifiedCycle` hypergraph is simple (`IsLoopless` and `HasNoMultipleEdges`). -/
theorem IsUnifiedCycle.isSimple (hH : IsUnifiedCycle H) : IsSimple H := by
  classical
  rcases hH with ⟨S, w, hcyc, hpw, hnd, hedges, _⟩
  let n := w.length; have hn3 : 3 ≤ n := hcyc.three_le_length
  have hparts_disj : ∀ {i j : Fin n}, i ≠ j →
      Disjoint (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).1
        (w.parts[j.val]'(by rw [ExactWalk.length_parts]; omega)).1 := fun {i j} hij ↦
    exactWalk_parts_tail_pairwise_disjoint_take (by omega) hpw i.isLt j.isLt
      (fun h ↦ hij (Fin.ext h))
  have hparts_ne : ∀ i : Fin n,
      (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).1.Nonempty := fun i ↦
    nonempty_of_mem_unifiedIndex (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).2
  have hget_n : (w.parts[n]'(by rw [ExactWalk.length_parts]; omega)).1 =
      (w.parts[0]'(by rw [ExactWalk.length_parts]; omega)).1 := by
    rw [congrArg Subtype.val (exactWalk_parts_getElem_length w),
      congrArg Subtype.val (exactWalk_parts_getElem_zero w)]
  have hstep : ∀ i : Fin n, ∃ A B : Finset V,
      A = (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).1 ∧
      B = (w.parts[(i.val + 1) % n]'(by
        rw [ExactWalk.length_parts]; have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega)).1 ∧
      Disjoint A B ∧
      A ∪ B = H.inc (w.edgeList[i.val]'(by rw [ExactWalk.length_edgeList]; exact i.isLt)) := by
    intro i; obtain ⟨A, B, hA, hB, hd, hu⟩ := step_disjoint_union_of_exactWalk w i.isLt
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hu; refine ⟨A, B, hA, ?_, hd, hu⟩
    by_cases hlt : i.val + 1 < n
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt; simp only [hmod]; exact hB
    · have heq : i.val + 1 = n := by have := i.isLt; omega
      have hmod : (i.val + 1) % n = 0 := by rw [heq, Nat.mod_self]
      simp only [hmod]; rw [hB]; simp only [heq, hget_n]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hedges e).mpr he)
    have hk' : k < n := by rwa [ExactWalk.length_edgeList] at hk
    obtain ⟨A, B, hA, hB, hd, hu⟩ := hstep ⟨k, hk'⟩
    rw [← hu, Finset.card_union_of_disjoint hd, hA, hB]
    exact Nat.add_le_add (Finset.card_pos.mpr (hparts_ne ⟨k, hk'⟩))
      (Finset.card_pos.mpr (hparts_ne ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩))
  · obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem ((hedges e₁).mpr he₁)
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem ((hedges e₂).mpr he₂)
    have hi₁' : i₁ < n := by rwa [ExactWalk.length_edgeList] at hi₁
    have hi₂' : i₂ < n := by rwa [ExactWalk.length_edgeList] at hi₂
    obtain ⟨A₁, B₁, hA₁, hB₁, _, hu₁⟩ := hstep ⟨i₁, hi₁'⟩
    obtain ⟨A₂, B₂, hA₂, hB₂, _, hu₂⟩ := hstep ⟨i₂, hi₂'⟩
    have hmem_part : ∀ a b c : Fin n,
        (w.parts[a.val]'(by rw [ExactWalk.length_parts]; omega)).1 ⊆
          (w.parts[b.val]'(by rw [ExactWalk.length_parts]; omega)).1 ∪
          (w.parts[c.val]'(by rw [ExactWalk.length_parts]; omega)).1 → a = b ∨ a = c := by
      intro a b c hsub; obtain ⟨x, hx⟩ := hparts_ne a
      rcases Finset.mem_union.mp (hsub hx) with hxb | hxc
      · left; by_contra hne; exact Finset.disjoint_left.mp (hparts_disj hne) hx hxb
      · right; by_contra hne; exact Finset.disjoint_left.mp (hparts_disj hne) hx hxc
    have hp1 := hmem_part ⟨i₁, hi₁'⟩ ⟨i₂, hi₂'⟩ ⟨(i₂ + 1) % n, Nat.mod_lt _ (by omega)⟩ (by
      rw [← hA₁, ← hA₂, ← hB₂, hu₂, ← heq, ← hu₁]; exact Finset.subset_union_left)
    have hp2 := hmem_part ⟨(i₁ + 1) % n, Nat.mod_lt _ (by omega)⟩ ⟨i₂, hi₂'⟩
      ⟨(i₂ + 1) % n, Nat.mod_lt _ (by omega)⟩ (by
      rw [← hB₁, ← hA₂, ← hB₂, hu₂, ← heq, ← hu₁]; exact Finset.subset_union_right)
    have hij : i₁ = i₂ := by
      rcases hp1 with h | h <;> rcases hp2 with h' | h' <;>
        have hv1 := congrArg Fin.val h <;> have hv2 := congrArg Fin.val h' <;>
        simp only [mod_succ_eq_ite hi₁', mod_succ_eq_ite hi₂'] at hv1 hv2 <;>
        split_ifs at hv1 hv2 <;> omega
    subst hij; rfl

/-- A hypergraph `H` admits a structured `UnifiedCycle H` if and only if `IsUnifiedCycle H`
holds (`Part1.tex`, lines 313, 603). -/
theorem nonempty_unifiedCycle_iff_isUnifiedCycle {H : MultiHypergraph V E} :
    Nonempty (UnifiedCycle H) ↔ IsUnifiedCycle H := by
  classical
  refine ⟨fun ⟨C⟩ ↦ isUnifiedCycle_of_unifiedCycle C, fun hH ↦ ?_⟩
  rcases hH with ⟨S, w, hcyc, hpw, hnd, hedges, hverts⟩
  let n := w.length; have hn3 : 3 ≤ n := hcyc.three_le_length
  have hget_n : (w.parts[n]'(by rw [ExactWalk.length_parts]; omega)).1 =
      (w.parts[0]'(by rw [ExactWalk.length_parts]; omega)).1 := by
    rw [congrArg Subtype.val (exactWalk_parts_getElem_length w),
      congrArg Subtype.val (exactWalk_parts_getElem_zero w)]
  refine ⟨{
    n := n
    three_le_n := hn3
    parts := fun i ↦ (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).1
    parts_nonempty := fun i ↦
      nonempty_of_mem_unifiedIndex (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).2
    parts_pairwise_disjoint := fun i j hij ↦
      exactWalk_parts_tail_pairwise_disjoint_take (by omega) hpw i.isLt j.isLt
        (fun h ↦ hij (Fin.ext h))
    edges := fun i ↦ w.edgeList[(i.val + n - 1) % n]'(by
      rw [ExactWalk.length_edgeList]; exact Nat.mod_lt _ (by omega))
    edges_injective := fun i j hij ↦ by
      have hidx := (hnd.getElem_inj_iff
        (hi := by rw [ExactWalk.length_edgeList]; exact Nat.mod_lt _ (by omega))
        (hj := by rw [ExactWalk.length_edgeList]; exact Nat.mod_lt _ (by omega))).mp hij
      rw [mod_pred_eq_ite (by omega) i.isLt, mod_pred_eq_ite (by omega) j.isLt] at hidx
      ext; have := i.isLt; have := j.isLt; split_ifs at hidx <;> omega
    edges_mem := fun i ↦ (hedges _).mp (List.getElem_mem _)
    edges_cover := fun e he ↦ by
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((hedges e).mpr he)
      rw [ExactWalk.length_edgeList] at hk
      refine ⟨⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
      have hmod : ((k + 1) % n + n - 1) % n = k := by
        rw [mod_succ_eq_ite hk]; split_ifs with h
        · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [mod_pred_eq_ite (by omega) (by omega)]; simp
      simp only [hmod]; exact hkx
    inc_edges := fun i ↦ by
      let k := (i.val + n - 1) % n; have hk : k < n := Nat.mod_lt _ (by omega)
      obtain ⟨A, B, hA, hB, _, hun⟩ := step_disjoint_union_of_exactWalk w hk
      rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hun ⊢
      have hk1 : (k + 1) % n = i.val := by
        rw [show k = if i.val = 0 then n - 1 else i.val - 1 from mod_pred_eq_ite (by omega) i.isLt]
        have := i.isLt; split_ifs with h
        · rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h]
        · rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt this
      have hB' : B = (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).1 := by
        by_cases hlt : k + 1 < n
        · have heq : k + 1 = i.val := by rw [← Nat.mod_eq_of_lt hlt, hk1]
          rw [hB]; congr 2
        · have heq : k + 1 = n := by omega
          have hi0 : i.val = 0 := by rw [← hk1, heq, Nat.mod_self]
          rw [hB]; simp only [heq, hi0, hget_n]
      rw [← hun, hA, hB']
    verts_covered := hverts }⟩

end UnifiedCycleStructure

/-! ### 3. Counting Parameters and Exact Associated-Graph Isomorphism -/

section CycleDecomposition

variable {V E : Type*} {H : MultiHypergraph V E}

/-- Number `p_i` of $K_2$ components contributed by the edge `edges i` joining `S_{i-1}` and
`S_i` (`Part1.tex`, Eq. `(del)`). -/
noncomputable def cycleK2StepCount (C : UnifiedCycle H) (i : Fin C.n) : ℕ :=
  have := C.three_le_n
  #(mixedComplPairs (C.parts ⟨(i.val + C.n - 1) % C.n, Nat.mod_lt _ (by omega)⟩) (C.parts i))

lemma cycleK2StepCount_def (C : UnifiedCycle H) (i : Fin C.n) :
    cycleK2StepCount C i =
      #(mixedComplPairs
        (C.parts ⟨(i.val + C.n - 1) % C.n, Nat.mod_lt _ (by have := C.three_le_n; omega)⟩)
        (C.parts i)) := by rfl

private lemma cycleK2StepCount_eq_cycPrev (C : UnifiedCycle H) (i : Fin C.n) :
    cycleK2StepCount C i =
      #(mixedComplPairs (C.parts (cycPrev C.three_le_n i)) (C.parts i)) := by rfl

/-- Total number `t₁` of $K_2$ components in `assocGraph H` (`Part1.tex`, Eq. `(t1)`). -/
noncomputable def cycleK2Count (C : UnifiedCycle H) : ℕ := ∑ i : Fin C.n, cycleK2StepCount C i

lemma cycleK2Count_def (C : UnifiedCycle H) :
    cycleK2Count C = ∑ i : Fin C.n, cycleK2StepCount C i := by rfl

/-- Total number `t₂` of $P_3$ components in `assocGraph H`. -/
noncomputable def cycleP3Count (C : UnifiedCycle H) : ℕ :=
  ∑ i : Fin C.n, #(properNonemptySubsets (C.parts i))

lemma cycleP3Count_def (C : UnifiedCycle H) :
    cycleP3Count C = ∑ i : Fin C.n, #(properNonemptySubsets (C.parts i)) := by rfl

/-- Piecewise binomial formula for `cycleK2StepCount C i` (`Part1.tex`, Eq. `(del)`). -/
theorem cycleK2StepCount_eq_p_piecewise (C : UnifiedCycle H) (i : Fin C.n) :
    cycleK2StepCount C i =
      if #(C.parts ⟨(i.val + C.n - 1) % C.n, Nat.mod_lt _ (by have := C.three_le_n; omega)⟩) = 1 ∨
          #(C.parts i) = 1 then 0
      else
        (∑ l₁ ∈ Finset.Ico 1 #(C.parts ⟨(i.val + C.n - 1) % C.n,
            Nat.mod_lt _ (by have := C.three_le_n; omega)⟩),
          ∑ l₂ ∈ Finset.Ico 1 #(C.parts i),
            (#(C.parts ⟨(i.val + C.n - 1) % C.n,
                Nat.mod_lt _ (by have := C.three_le_n; omega)⟩)).choose l₁ *
              (#(C.parts i)).choose l₂) / 2 := by
  have hdisj := C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i)
  change Disjoint (C.parts (cycPrev C.three_le_n i)) (C.parts i) at hdisj
  split_ifs with h1
  · rw [cycleK2StepCount_eq_cycPrev, card_mixedComplPairs hdisj]
    rcases h1 with hL | hR
    · change #(C.parts (cycPrev C.three_le_n i)) = 1 at hL; simp [hL]
    · simp [hR]
  · rw [cycleK2StepCount_eq_cycPrev,
      card_mixedComplPairs_eq_sum_choose (C.parts_nonempty _) (C.parts_nonempty i) hdisj]; rfl

/-- Additive partition-count conservation identity `n + t₁ + 2 * t₂ = ∑ e ∈ H.edges, |τ(e)|`. -/
theorem add_two_mul_cycleP3Count_eq (C : UnifiedCycle H) :
    C.n + cycleK2Count C + 2 * cycleP3Count C = ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) := by
  classical
  have hstep : ∀ i : Fin C.n,
      1 + #(properNonemptySubsets (C.parts (cycPrev C.three_le_n i))) +
          #(properNonemptySubsets (C.parts i)) + cycleK2StepCount C i =
        #(twoPartitions (H.inc (C.edges i))) := by
    intro i
    have h := two_mul_add_one_add_card_mixedComplPairs
      (C.parts_nonempty (cycPrev C.three_le_n i)) (C.parts_nonempty i)
      (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i))
    rw [cycInc C i, cycleK2StepCount_eq_cycPrev]; convert h
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hstep i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  have hprev :
      ∑ i : Fin C.n, #(properNonemptySubsets (C.parts (cycPrev C.three_le_n i))) =
        cycleP3Count C := by
    rw [cycleP3Count_def]
    exact Fintype.sum_bijective (cycPrev C.three_le_n)
      ⟨cycPrev_injective C.three_le_n, cycPrev_surjective C.three_le_n⟩ _ _ fun _ ↦ rfl
  have hedge : ∑ i : Fin C.n, #(twoPartitions (H.inc (C.edges i))) =
      ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) :=
    Finset.sum_bij (fun i _ ↦ C.edges i) (fun i _ ↦ C.edges_mem i)
      (fun _ _ _ _ h ↦ C.edges_injective h)
      (fun e he ↦ let ⟨i, hi⟩ := C.edges_cover e he; ⟨i, Finset.mem_univ i, hi⟩) fun _ _ ↦ rfl
  rw [hprev, ← cycleP3Count_def, ← cycleK2Count_def, hedge] at hsum; omega

/-- Unconditional identity `2 * t₂ = (∑ e ∈ H.edges, #(twoPartitions (H.inc e))) - n - t₁`
(`Part1.tex`, Theorem 7.1(iii)). -/
theorem two_mul_cycleP3Count_eq (C : UnifiedCycle H) :
    2 * cycleP3Count C =
      (∑ e ∈ H.edges, #(twoPartitions (H.inc e))) - C.n - cycleK2Count C := by
  have h := add_two_mul_cycleP3Count_eq C; omega

private abbrev cycK2Pairs (C : UnifiedCycle H) (i : Fin C.n) :=
  {Q : Finset (Finset V) // Q ∈ mixedComplPairs (C.parts (cycPrev C.three_le_n i)) (C.parts i)}

private abbrev cycP3Parts (C : UnifiedCycle H) (j : Fin C.n) :=
  {T : Finset V // T ∈ properNonemptySubsets (C.parts j)}

private noncomputable def cycK2Rep (C : UnifiedCycle H) (i : Fin C.n) (Q : cycK2Pairs C i)
    (b : Fin 2) : Finset V :=
  mixedComplRep (C.parts_nonempty (cycPrev C.three_le_n i)) Q b

private noncomputable def cycToSet (C : UnifiedCycle H) :
    (Fin C.n ⊕ (Σ i : Fin C.n, cycK2Pairs C i) × Fin 2) ⊕
        (Σ j : Fin C.n, cycP3Parts C j) × Fin 3 →
      unifiedIndex H
  | .inl (.inl j) => ⟨C.parts j, mem_unifiedIndex_of_unifiedCycle C j⟩
  | .inl (.inr (⟨i, Q⟩, b)) =>
      ⟨cycK2Rep C i Q b, by
        classical
        have hp := mixedComplRep_props (C.parts_nonempty (cycPrev C.three_le_n i))
          (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i)) Q
        have hsub : cycK2Rep C i Q b ⊂ H.inc (C.edges i) := by
          rw [cycInc]; fin_cases b <;> dsimp [cycK2Rep] at * <;>
            refine Finset.ssubset_iff_subset_ne.mpr ⟨hp.2.2.2.1 ▸ ?_, fun h ↦ ?_⟩
          · exact Finset.subset_union_left
          · obtain ⟨x, hx⟩ := hp.2.2.2.2.2.2.2.2.1
            exact Finset.disjoint_left.mp hp.2.2.1 (h ▸ hp.2.2.2.1 ▸
              Finset.subset_union_right (Finset.inter_subset_left hx)) (Finset.inter_subset_left hx)
          · exact Finset.subset_union_right
          · obtain ⟨x, hx⟩ := hp.2.2.2.2.1
            exact Finset.disjoint_left.mp hp.2.2.1 (Finset.inter_subset_left hx) (h ▸ hp.2.2.2.1 ▸
              Finset.subset_union_left (Finset.inter_subset_left hx))
        have hne : (cycK2Rep C i Q b).Nonempty := by
          fin_cases b <;> dsimp [cycK2Rep]
          · exact hp.2.2.2.2.1.mono Finset.inter_subset_left
          · exact hp.2.2.2.2.2.2.2.2.1.mono Finset.inter_subset_left
        exact mem_unifiedIndex_iff.mpr (Or.inr ⟨C.edges i, C.edges_mem i, hne, hsub⟩)⟩
  | .inr (⟨j, T⟩, b) =>
      let _ := Classical.decEq V
      have hT := mem_properNonemptySubsets_iff.mp T.2
      match b with
      | 0 => ⟨C.parts (cycPrev C.three_le_n j) ∪ (C.parts j \ T.1), by
          refine mem_unifiedIndex_iff.mpr (Or.inr ⟨C.edges j, C.edges_mem j,
            (C.parts_nonempty _).mono Finset.subset_union_left, ?_⟩)
          rw [cycInc]; refine Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.union_subset_union_right Finset.sdiff_subset, fun heq ↦ ?_⟩
          obtain ⟨x, hx⟩ := hT.1
          rcases Finset.mem_union.mp (heq ▸ Finset.subset_union_right (hT.2.subset hx)) with
            hx1 | hx2
          · exact Finset.disjoint_left.mp
              (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n j)) hx1 (hT.2.subset hx)
          · exact (Finset.mem_sdiff.mp hx2).2 hx⟩
      | 1 => ⟨T.1, mem_unifiedIndex_iff.mpr (Or.inr ⟨C.edges j, C.edges_mem j, hT.1,
          Finset.ssubset_of_ssubset_of_subset hT.2 (cycInc C j ▸ Finset.subset_union_right)⟩)⟩
      | 2 => ⟨(C.parts j \ T.1) ∪ C.parts (cycNext C.three_le_n j), by
          let j' := cycNext C.three_le_n j
          have hinc' : H.inc (C.edges j') = C.parts j ∪ C.parts j' := by
            rw [cycInc C j', cycPrev_cycNext]
          refine mem_unifiedIndex_iff.mpr (Or.inr ⟨C.edges j', C.edges_mem j',
            (C.parts_nonempty j').mono Finset.subset_union_right, ?_⟩)
          rw [hinc']; refine Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.union_subset_union_left Finset.sdiff_subset, fun heq ↦ ?_⟩
          obtain ⟨x, hx⟩ := hT.1
          rcases Finset.mem_union.mp (heq ▸ Finset.subset_union_left (hT.2.subset hx)) with
            hx1 | hx2
          · exact (Finset.mem_sdiff.mp hx1).2 hx
          · exact Finset.disjoint_left.mp
              (C.parts_pairwise_disjoint (cycNext_ne C.three_le_n j).symm)
              (hT.2.subset hx) hx2⟩

private noncomputable def cycHitParts (C : UnifiedCycle H) [DecidableEq V] (X : Finset V) :
    Finset (Fin C.n) :=
  let _ := Classical.decPred fun k : Fin C.n ↦ (X ∩ C.parts k).Nonempty
  Finset.univ.filter fun k : Fin C.n ↦ (X ∩ C.parts k).Nonempty

private lemma mem_cycHitParts (C : UnifiedCycle H) [DecidableEq V] {X : Finset V} {k : Fin C.n} :
    k ∈ cycHitParts C X ↔ (X ∩ C.parts k).Nonempty := by simp [cycHitParts]

private noncomputable def cycFullParts (C : UnifiedCycle H) (X : Finset V) :
    Finset (Fin C.n) :=
  let _ := Classical.decPred fun k : Fin C.n ↦ C.parts k ⊆ X
  Finset.univ.filter fun k : Fin C.n ↦ C.parts k ⊆ X

private lemma mem_cycFullParts (C : UnifiedCycle H) {X : Finset V} {k : Fin C.n} :
    k ∈ cycFullParts C X ↔ C.parts k ⊆ X := by simp [cycFullParts]

private lemma cycHitFull_spec (C : UnifiedCycle H) [DecidableEq V] (u) :
    cycHitParts C (cycToSet C u).1 = (match u with
      | .inl (.inl j) => {j}
      | .inl (.inr (⟨i, _⟩, _)) => {cycPrev C.three_le_n i, i}
      | .inr (⟨j, _⟩, 0) => {cycPrev C.three_le_n j, j}
      | .inr (⟨j, _⟩, 1) => {j}
      | .inr (⟨j, _⟩, 2) => {j, cycNext C.three_le_n j}) ∧
    cycFullParts C (cycToSet C u).1 = (match u with
      | .inl (.inl j) => {j}
      | .inl (.inr _) => ∅
      | .inr (⟨j, _⟩, 0) => {cycPrev C.three_le_n j}
      | .inr (⟨_, _⟩, 1) => ∅
      | .inr (⟨j, _⟩, 2) => {cycNext C.three_le_n j}) := by
  have hhit1 : ∀ {A : Finset V} {j : Fin C.n}, A.Nonempty → A ⊆ C.parts j →
      cycHitParts C A = {j} := fun hAne hAj ↦ by
    ext k; rw [mem_cycHitParts, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ by_contra fun hne ↦ Finset.disjoint_left.mp
      (C.parts_pairwise_disjoint hne) (Finset.mem_inter.mp hx).2
      (hAj (Finset.mem_inter.mp hx).1), fun hk ↦ hk ▸ hAne.mono fun x hx ↦
        Finset.mem_inter.mpr ⟨hx, hAj hx⟩⟩
  have hhit2 : ∀ {A B : Finset V} {a b : Fin C.n}, A.Nonempty → B.Nonempty →
      A ⊆ C.parts a → B ⊆ C.parts b → cycHitParts C (A ∪ B) = {a, b} :=
    fun hAne hBne hAa hBb ↦ by
      ext k; rw [mem_cycHitParts, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).1 with hxa | hxb
        · left; by_contra hne
          exact Finset.disjoint_left.mp (C.parts_pairwise_disjoint hne)
            (Finset.mem_inter.mp hx).2 (hAa hxa)
        · right; by_contra hne
          exact Finset.disjoint_left.mp (C.parts_pairwise_disjoint hne)
            (Finset.mem_inter.mp hx).2 (hBb hxb)
      · rintro (rfl | rfl)
        · obtain ⟨x, hx⟩ := hAne
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hAa hx⟩⟩
        · obtain ⟨x, hx⟩ := hBne
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, hBb hx⟩⟩
  have hfull_empty : ∀ {X : Finset V}, (∀ k : Fin C.n, ¬ C.parts k ⊆ X) →
      cycFullParts C X = ∅ := fun h ↦ by ext k; rw [mem_cycFullParts]; simpa using h k
  have hfull_union : ∀ {a b : Fin C.n} {B : Finset V}, a ≠ b → B ⊆ C.parts b →
      ¬ C.parts b ⊆ B → cycFullParts C (C.parts a ∪ B) = {a} := by
    intro a b B hab hBb hnot; ext k; rw [mem_cycFullParts, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ Finset.subset_union_left⟩
    rcases subset_parts_union_imp C (C.parts_nonempty k) le_rfl
        (hk.trans (Finset.union_subset_union_right hBb)) with rfl | rfl
    · rfl
    · exfalso; apply hnot; intro x hx
      rcases Finset.mem_union.mp (hk hx) with h1 | h2
      · exact (Finset.disjoint_left.mp (C.parts_pairwise_disjoint hab) h1 hx).elim
      · exact h2
  rcases u with (j | ⟨⟨i, Q⟩, b⟩) | ⟨⟨j, T⟩, b⟩
  · refine ⟨hhit1 (C.parts_nonempty j) le_rfl, ?_⟩
    ext k; rw [mem_cycFullParts, Finset.mem_singleton]; dsimp [cycToSet]
    exact ⟨fun hsub ↦ by_contra fun hne ↦ by
      obtain ⟨x, hx⟩ := C.parts_nonempty k
      exact Finset.disjoint_left.mp (C.parts_pairwise_disjoint hne) hx (hsub hx),
      fun hk ↦ hk ▸ le_rfl⟩
  · have hp := mixedComplRep_props (C.parts_nonempty (cycPrev C.three_le_n i))
      (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i)) Q
    have hsub : (cycToSet C (.inl (.inr (⟨i, Q⟩, b)))).1 ⊆
        C.parts (cycPrev C.three_le_n i) ∪ C.parts i := by
      dsimp [cycToSet, cycK2Rep]; fin_cases b
      · exact hp.2.2.2.1 ▸ Finset.subset_union_left
      · exact hp.2.2.2.1 ▸ Finset.subset_union_right
    have hnot : ∀ k : Fin C.n, ¬ C.parts k ⊆ (cycToSet C (.inl (.inr (⟨i, Q⟩, b)))).1 := by
      intro k hk
      rcases subset_parts_union_imp C (C.parts_nonempty k) le_rfl (hk.trans hsub) with rfl | rfl <;>
        have hinter := Finset.subset_inter hk le_rfl <;>
        fin_cases b <;> dsimp [cycToSet, cycK2Rep] at *
      · exact hp.2.2.2.2.2.1.not_subset hinter
      · exact hp.2.2.2.2.2.2.2.2.2.1.not_subset hinter
      · exact hp.2.2.2.2.2.2.2.1.not_subset hinter
      · exact hp.2.2.2.2.2.2.2.2.2.2.2.1.not_subset hinter
    refine ⟨?_, hfull_empty hnot⟩
    ext k; rw [mem_cycHitParts, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨x, hx⟩; rw [Finset.mem_inter] at hx
      rcases Finset.mem_union.mp (hsub hx.1) with hx1 | hx2
      · left; by_contra hne; exact Finset.disjoint_left.mp (C.parts_pairwise_disjoint hne) hx.2 hx1
      · right; by_contra hne; exact Finset.disjoint_left.mp (C.parts_pairwise_disjoint hne) hx.2 hx2
    · rintro (rfl | rfl) <;> fin_cases b <;> dsimp [cycToSet, cycK2Rep]
      · exact hp.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.2.2.2.2.1
  · have hT := mem_properNonemptySubsets_iff.mp T.2
    have hBne := Finset.sdiff_nonempty.mpr hT.2.not_subset
    have hnot_sdiff : ¬ C.parts j ⊆ C.parts j \ T.1 := fun h ↦ by
      obtain ⟨x, hx⟩ := hT.1; exact (Finset.mem_sdiff.mp (h (hT.2.subset hx))).2 hx
    fin_cases b <;> dsimp [cycToSet] <;>
      try rw [Subsingleton.elim (Classical.decEq V) inferInstance]
    · exact ⟨hhit2 (C.parts_nonempty _) hBne le_rfl Finset.sdiff_subset,
        hfull_union (cycPrev_ne C.three_le_n j) Finset.sdiff_subset hnot_sdiff⟩
    · refine ⟨hhit1 hT.1 hT.2.subset, hfull_empty fun k hk ↦ ?_⟩
      obtain ⟨x, hx⟩ := C.parts_nonempty k
      have hkj : k = j := by_contra fun hne ↦
        Finset.disjoint_left.mp (C.parts_pairwise_disjoint hne) hx (hT.2.subset (hk hx))
      exact hT.2.not_subset (hkj ▸ hk)
    · refine ⟨hhit2 hBne (C.parts_nonempty _) Finset.sdiff_subset le_rfl, ?_⟩
      rw [Finset.union_comm]
      exact hfull_union (cycNext_ne C.three_le_n j) Finset.sdiff_subset hnot_sdiff

private lemma cycToSet_injective (C : UnifiedCycle H) : Function.Injective (cycToSet C) := by
  classical
  intro u v huv
  have hval : (cycToSet C u).1 = (cycToSet C v).1 := congrArg Subtype.val huv
  have hhit := (cycHitFull_spec C u).1.symm.trans (congrArg (cycHitParts C) hval |>.trans
    (cycHitFull_spec C v).1)
  have hfull := (cycHitFull_spec C u).2.symm.trans (congrArg (cycFullParts C) hval |>.trans
    (cycHitFull_spec C v).2)
  have hdiff : cycHitParts C (cycToSet C u).1 \ cycFullParts C (cycToSet C u).1 =
      cycHitParts C (cycToSet C v).1 \ cycFullParts C (cycToSet C v).1 := by rw [hval]
  rw [(cycHitFull_spec C u).1, (cycHitFull_spec C u).2,
    (cycHitFull_spec C v).1, (cycHitFull_spec C v).2] at hdiff
  have hch := congrArg Finset.card hhit; have hcf := congrArg Finset.card hfull
  rcases u with (j₁ | ⟨⟨i₁, Q₁⟩, b₁⟩) | ⟨⟨j₁, T₁⟩, b₁⟩ <;>
      rcases v with (j₂ | ⟨⟨i₂, Q₂⟩, b₂⟩) | ⟨⟨j₂, T₂⟩, b₂⟩
  · simp only [Finset.singleton_inj] at hhit; rw [hhit]
  · simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega
  · fin_cases b₂ <;> simp only [Finset.card_singleton, Finset.card_empty,
      Finset.card_pair (cycPrev_ne C.three_le_n j₂),
      Finset.card_pair (cycNext_ne C.three_le_n j₂).symm] at hch hcf <;> omega
  · simp only [Finset.card_empty, Finset.card_singleton] at hcf; omega
  · dsimp only at hhit
    have hi1 : cycPrev C.three_le_n i₁ = cycPrev C.three_le_n i₂ ∨
        cycPrev C.three_le_n i₁ = i₂ := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        (Finset.ext_iff.mp hhit (cycPrev C.three_le_n i₁)).mp (Finset.mem_insert_self _ _)
    have hi2 : i₁ = cycPrev C.three_le_n i₂ ∨ i₁ = i₂ := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        (Finset.ext_iff.mp hhit i₁).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hi : i₁ = i₂ := cyc_pair_sub_imp C.three_le_n hi1 hi2; subst hi
    have hdisj := C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i₁)
    have hp₁ := mixedComplRep_props (C.parts_nonempty (cycPrev C.three_le_n i₁)) hdisj Q₁
    have hp₂ := mixedComplRep_props (C.parts_nonempty (cycPrev C.three_le_n i₁)) hdisj Q₂
    have hQ : Q₁ = Q₂ := Subtype.ext <| by
      have hm1 : (cycToSet C (.inl (.inr (⟨i₁, Q₁⟩, b₁)))).1 ∈ Q₁.1 := by
        fin_cases b₁ <;> [exact hp₁.1; exact hp₁.2.1]
      have hm2 : (cycToSet C (.inl (.inr (⟨i₁, Q₁⟩, b₁)))).1 ∈ Q₂.1 := by
        rw [hval]; fin_cases b₂ <;> [exact hp₂.1; exact hp₂.2.1]
      rw [mixedComplPairs_pair_eq hdisj Q₁.2 hm1, mixedComplPairs_pair_eq hdisj Q₂.2 hm2]
    subst hQ
    have hb : b₁ = b₂ := by
      have hm : Classical.choose (C.parts_nonempty (cycPrev C.three_le_n i₁)) ∈
          (cycToSet C (.inl (.inr (⟨i₁, Q₁⟩, b₁)))).1 ↔
          Classical.choose (C.parts_nonempty (cycPrev C.three_le_n i₁)) ∈
          (cycToSet C (.inl (.inr (⟨i₁, Q₁⟩, b₂)))).1 := by rw [hval]
      fin_cases b₁ <;> fin_cases b₂ <;> dsimp [cycToSet, cycK2Rep] at hm <;> first
        | rfl
        | exact absurd (hm.mp hp₁.2.2.2.2.2.2.2.2.2.2.2.2.1) hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2
        | exact absurd (hm.mpr hp₁.2.2.2.2.2.2.2.2.2.2.2.2.1) hp₁.2.2.2.2.2.2.2.2.2.2.2.2.2
    subst hb; rfl
  · fin_cases b₂ <;> simp only [Finset.card_pair (cycPrev_ne C.three_le_n i₁),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₁ <;> simp only [Finset.card_pair (cycPrev_ne C.three_le_n j₁),
      Finset.card_pair (cycNext_ne C.three_le_n j₁).symm,
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · fin_cases b₁ <;> simp only [Finset.card_pair (cycPrev_ne C.three_le_n i₂),
      Finset.card_singleton, Finset.card_empty] at hch hcf <;> omega
  · have hT1 := mem_properNonemptySubsets_iff.mp T₁.2
    have hT2 := mem_properNonemptySubsets_iff.mp T₂.2
    have hpair_diff0 : ∀ j : Fin C.n,
        ({cycPrev C.three_le_n j, j} \ {cycPrev C.three_le_n j} : Finset (Fin C.n)) = {j} :=
      fun j ↦ by rw [Finset.insert_eq, Finset.union_sdiff_cancel_left
        (Finset.disjoint_singleton.mpr (cycPrev_ne C.three_le_n j))]
    have hpair_diff2 : ∀ j : Fin C.n,
        ({j, cycNext C.three_le_n j} \ {cycNext C.three_le_n j} : Finset (Fin C.n)) = {j} :=
      fun j ↦ by rw [Finset.pair_comm, Finset.insert_eq, Finset.union_sdiff_cancel_left
        (Finset.disjoint_singleton.mpr (cycNext_ne C.three_le_n j))]
    fin_cases b₁ <;> fin_cases b₂ <;> dsimp only at hhit hfull hch hcf hdiff <;>
      try (simp only [Finset.card_singleton, Finset.card_empty] at hcf; omega)
    · simp only [Finset.singleton_inj] at hfull
      have hj := cycPrev_injective C.three_le_n hfull; subst hj
      have hT : T₁ = T₂ := Subtype.ext <| by
        have hv := congrArg (fun S ↦ C.parts j₁ \ S) hval
        dsimp [cycToSet] at hv; rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hv
        rwa [sdiff_union_sdiff_right (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n j₁))
          hT1.2.subset, sdiff_union_sdiff_right
          (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n j₁)) hT2.2.subset] at hv
      subst hT; rfl
    · simp only [Finset.singleton_inj] at hfull
      rw [hpair_diff0, hpair_diff2, Finset.singleton_inj] at hdiff; subst hdiff
      exact absurd hfull (cycPrev_ne_cycNext C.three_le_n j₁)
    · simp only [Finset.singleton_inj] at hhit; subst hhit
      have hT : T₁ = T₂ := Subtype.ext hval; subst hT; rfl
    · simp only [Finset.singleton_inj] at hfull
      rw [hpair_diff2, hpair_diff0, Finset.singleton_inj] at hdiff; subst hdiff
      exact absurd hfull.symm (cycPrev_ne_cycNext C.three_le_n j₁)
    · simp only [Finset.singleton_inj] at hfull
      have hj : j₁ = j₂ := by simpa [cycPrev_cycNext] using congrArg (cycPrev C.three_le_n) hfull
      subst hj
      have hT : T₁ = T₂ := Subtype.ext <| by
        have hv := congrArg (fun S ↦ C.parts j₁ \ S) hval
        dsimp [cycToSet] at hv; rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hv
        rwa [sdiff_union_sdiff_left
          (C.parts_pairwise_disjoint (cycNext_ne C.three_le_n j₁).symm) hT1.2.subset,
          sdiff_union_sdiff_left
          (C.parts_pairwise_disjoint (cycNext_ne C.three_le_n j₁).symm) hT2.2.subset] at hv
      subst hT; rfl

private lemma cyc_pair_classify (C : UnifiedCycle H) [DecidableEq V] (m : Fin C.n)
    {A B : unifiedIndex H} (hdisj_AB : Disjoint A.1 B.1)
    (hun_AB : A.1 ∪ B.1 = H.inc (C.edges m)) :
    ∃ u v, cycToSet C u = A ∧ cycToSet C v = B ∧
      ((∃ i₁ i₂, u = .inl (.inl i₁) ∧ v = .inl (.inl i₂) ∧
          (SimpleGraph.cycleGraph C.n).Adj i₁ i₂) ∨
       (∃ i Q b₁ b₂, u = .inl (.inr (⟨i, Q⟩, b₁)) ∧ v = .inl (.inr (⟨i, Q⟩, b₂)) ∧ b₁ ≠ b₂) ∨
       (∃ j T b₁ b₂, u = .inr (⟨j, T⟩, b₁) ∧ v = .inr (⟨j, T⟩, b₂) ∧
          (SimpleGraph.pathGraph 3).Adj b₁ b₂)) := by
  have hinc := cycInc C m
  have hdisj := C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n m)
  let S₁ := C.parts (cycPrev C.three_le_n m); let S₂ := C.parts m
  let A₁ := A.1 ∩ S₁; let A₂ := A.1 ∩ S₂
  have hA_sub : A.1 ⊆ S₁ ∪ S₂ := by rw [← hinc, ← hun_AB]; exact Finset.subset_union_left
  have hA_dec : A.1 = A₁ ∪ A₂ := by
    ext x; simp only [A₁, A₂, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx ↦ (Finset.mem_union.mp (hA_sub hx)).elim (fun h1 ↦ Or.inl ⟨hx, h1⟩)
      fun h2 ↦ Or.inr ⟨hx, h2⟩, fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ h2.1⟩
  have hB_eq : B.1 = (S₁ ∪ S₂) \ A.1 := by
    rw [← hinc, ← hun_AB, Finset.union_sdiff_cancel_left hdisj_AB]
  have hAne := nonempty_of_mem_unifiedIndex A.2; have hBne := nonempty_of_mem_unifiedIndex B.2
  have hAssub : A.1 ⊂ S₁ ∪ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun h ↦ by
    obtain ⟨x, hx⟩ := hBne
    exact Finset.disjoint_left.mp hdisj_AB (h ▸ (hinc ▸ hun_AB ▸ Finset.subset_union_right hx)) hx⟩
  by_cases hA₁ : A₁.Nonempty <;> by_cases hA₂ : A₂.Nonempty
  · by_cases h1full : A₁ = S₁
    · have hA₂_ne : A₂ ≠ S₂ := fun h2f ↦ hAssub.ne (by rw [hA_dec, h1full, h2f])
      let T : cycP3Parts C m := ⟨S₂ \ A₂,
        properNonemptySubsets_sdiff Finset.inter_subset_right hA₂ hA₂_ne⟩
      refine ⟨.inr (⟨m, T⟩, 0), .inr (⟨m, T⟩, 1), Subtype.ext ?_, Subtype.ext ?_,
        Or.inr (Or.inr ⟨m, T, 0, 1, rfl, rfl, by decide⟩)⟩
      · dsimp [cycToSet]; rw [Subsingleton.elim (Classical.decEq V) inferInstance,
          Finset.sdiff_sdiff_eq_self Finset.inter_subset_right]
        exact (congrArg (· ∪ A₂) h1full.symm).trans hA_dec.symm
      · dsimp [cycToSet]; rw [hB_eq, hA_dec, h1full, disjoint_sdiff_union_compl hdisj le_rfl
          Finset.inter_subset_right, Finset.sdiff_self, Finset.empty_union]
    · by_cases h2full : A₂ = S₂
      · let T : cycP3Parts C (cycPrev C.three_le_n m) := ⟨S₁ \ A₁,
          properNonemptySubsets_sdiff Finset.inter_subset_right hA₁ h1full⟩
        refine ⟨.inr (⟨cycPrev C.three_le_n m, T⟩, 2), .inr (⟨cycPrev C.three_le_n m, T⟩, 1),
          Subtype.ext ?_, Subtype.ext ?_,
          Or.inr (Or.inr ⟨cycPrev C.three_le_n m, T, 2, 1, rfl, rfl, by decide⟩)⟩
        · dsimp [cycToSet]; rw [Subsingleton.elim (Classical.decEq V) inferInstance,
            cycNext_cycPrev, Finset.sdiff_sdiff_eq_self Finset.inter_subset_right]
          exact (congrArg (A₁ ∪ ·) h2full.symm).trans hA_dec.symm
        · dsimp [cycToSet]; rw [hB_eq, hA_dec, h2full, disjoint_sdiff_union_compl hdisj
            Finset.inter_subset_right le_rfl, Finset.sdiff_self, Finset.union_empty]
      · let Q : cycK2Pairs C m := ⟨{A₁ ∪ A₂, (S₁ \ A₁) ∪ (S₂ \ A₂)},
          mem_mixedComplPairs_iff.mpr ⟨A₁, mem_properNonemptySubsets_iff.mpr
            ⟨hA₁, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, h1full⟩⟩,
          A₂, mem_properNonemptySubsets_iff.mpr
            ⟨hA₂, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, h2full⟩⟩, rfl⟩⟩
        have hp := mixedComplRep_props (C.parts_nonempty (cycPrev C.three_le_n m)) hdisj Q
        have hpair : Q.1 = {cycK2Rep C m Q 0, cycK2Rep C m Q 1} := by
          dsimp [cycK2Rep]; rw [mixedComplPairs_pair_eq hdisj Q.2 hp.1, mixedComplRep_one]
        have hAelem : A.1 = cycK2Rep C m Q 0 ∨ A.1 = cycK2Rep C m Q 1 := by
          simpa [hpair] using (show A.1 ∈ Q.1 by rw [hA_dec]; exact Finset.mem_insert_self _ _)
        rcases hAelem with h0 | h1
        · refine ⟨.inl (.inr (⟨m, Q⟩, 0)), .inl (.inr (⟨m, Q⟩, 1)), Subtype.ext h0.symm,
            Subtype.ext ?_, Or.inr (Or.inl ⟨m, Q, 0, 1, rfl, rfl, by decide⟩)⟩
          dsimp [cycToSet, cycK2Rep]; dsimp [cycK2Rep] at h0
          dsimp [S₁, S₂] at hB_eq; rw [hB_eq, h0]; exact mixedComplRep_one _ Q
        · refine ⟨.inl (.inr (⟨m, Q⟩, 1)), .inl (.inr (⟨m, Q⟩, 0)), Subtype.ext h1.symm,
            Subtype.ext ?_, Or.inr (Or.inl ⟨m, Q, 1, 0, rfl, rfl, by decide⟩)⟩
          dsimp [cycToSet, cycK2Rep]; dsimp [cycK2Rep] at h1
          dsimp [S₁, S₂] at hB_eq
          rw [hB_eq, h1, ← hp.2.2.2.1, Finset.union_sdiff_cancel_right hp.2.2.1]
  · have hA1 : A.1 = A₁ := by
      rw [hA_dec, Finset.not_nonempty_iff_eq_empty.mp hA₂, Finset.union_empty]
    by_cases h1full : A₁ = S₁
    · refine ⟨.inl (.inl (cycPrev C.three_le_n m)), .inl (.inl m),
        Subtype.ext (hA1.trans h1full).symm, Subtype.ext ?_, Or.inl ⟨cycPrev C.three_le_n m, m,
          rfl, rfl, by simpa [cycNext_cycPrev] using
            cycleGraph_adj_cycNext C.three_le_n (cycPrev C.three_le_n m)⟩⟩
      dsimp [cycToSet]; rw [hB_eq, hA1, h1full, Finset.union_sdiff_cancel_left hdisj]
    · let T : cycP3Parts C (cycPrev C.three_le_n m) := ⟨A.1, mem_properNonemptySubsets_iff.mpr
        ⟨hAne, Finset.ssubset_iff_subset_ne.mpr ⟨hA1 ▸ Finset.inter_subset_right, hA1 ▸ h1full⟩⟩⟩
      refine ⟨.inr (⟨cycPrev C.three_le_n m, T⟩, 1), .inr (⟨cycPrev C.three_le_n m, T⟩, 2),
        rfl, Subtype.ext ?_, Or.inr (Or.inr ⟨cycPrev C.three_le_n m, T, 1, 2, rfl, rfl, by decide⟩)⟩
      dsimp [cycToSet]; rw [Subsingleton.elim (Classical.decEq V) inferInstance, cycNext_cycPrev,
        hB_eq, union_sdiff_subset_left hdisj (hA1 ▸ Finset.inter_subset_right)]
  · have hA2 : A.1 = A₂ := by
      rw [hA_dec, Finset.not_nonempty_iff_eq_empty.mp hA₁, Finset.empty_union]
    by_cases h2full : A₂ = S₂
    · refine ⟨.inl (.inl m), .inl (.inl (cycPrev C.three_le_n m)),
        Subtype.ext (hA2.trans h2full).symm, Subtype.ext ?_,
        Or.inl ⟨m, cycPrev C.three_le_n m, rfl, rfl, cycleGraph_adj_cycPrev C.three_le_n m⟩⟩
      dsimp [cycToSet]; rw [hB_eq, hA2, h2full, Finset.union_sdiff_cancel_right hdisj]
    · let T : cycP3Parts C m := ⟨A.1, mem_properNonemptySubsets_iff.mpr
        ⟨hAne, Finset.ssubset_iff_subset_ne.mpr ⟨hA2 ▸ Finset.inter_subset_right, hA2 ▸ h2full⟩⟩⟩
      refine ⟨.inr (⟨m, T⟩, 1), .inr (⟨m, T⟩, 0), rfl, Subtype.ext ?_,
        Or.inr (Or.inr ⟨m, T, 1, 0, rfl, rfl, by decide⟩)⟩
      dsimp [cycToSet]; rw [Subsingleton.elim (Classical.decEq V) inferInstance,
        hB_eq, union_sdiff_subset_right hdisj (hA2 ▸ Finset.inter_subset_right)]
  · exact absurd (by rw [hA_dec, Finset.not_nonempty_iff_eq_empty.mp hA₁,
      Finset.not_nonempty_iff_eq_empty.mp hA₂, Finset.empty_union]) hAne.ne_empty

private lemma cycToSet_surjective (C : UnifiedCycle H) : Function.Surjective (cycToSet C) := by
  classical
  intro A
  have hAsub : ∃ m : Fin C.n, A.1.Nonempty ∧ A.1 ⊂ H.inc (C.edges m) := by
    rcases mem_unifiedIndex_iff.mp A.2 with ⟨v, hv, hAv⟩ | ⟨e, he, hAne, hsub⟩
    · obtain ⟨e, he, hve⟩ := C.verts_covered v hv
      obtain ⟨m, rfl⟩ := C.edges_cover e he
      have h2 : 2 ≤ #(H.inc (C.edges m)) := by
        rw [cycInc, Finset.card_union_of_disjoint
          (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n m))]
        exact Nat.add_le_add (Finset.card_pos.mpr (C.parts_nonempty _))
          (Finset.card_pos.mpr (C.parts_nonempty m))
      refine ⟨m, hAv ▸ Finset.singleton_nonempty v, Finset.ssubset_iff_subset_ne.mpr
        ⟨hAv ▸ Finset.singleton_subset_iff.mpr hve, fun heq ↦ by
          have hc : #A.1 = 1 := by rw [hAv, Finset.card_singleton]
          rw [heq] at hc; omega⟩⟩
    · obtain ⟨m, rfl⟩ := C.edges_cover e he; exact ⟨m, hAne, hsub⟩
  rcases hAsub with ⟨m, _, hAsub⟩
  let B : unifiedIndex H := ⟨H.inc (C.edges m) \ A.1, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨C.edges m, C.edges_mem m, Finset.sdiff_nonempty.mpr hAsub.not_subset,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
        obtain ⟨x, hx⟩ := nonempty_of_mem_unifiedIndex A.2
        exact (Finset.mem_sdiff.mp (heq ▸ hAsub.subset hx)).2 hx⟩⟩)⟩
  obtain ⟨u, _, hu, _⟩ := cyc_pair_classify C m (B := B) disjoint_sdiff_self_right
    (Finset.union_sdiff_of_subset hAsub.subset)
  exact ⟨u, hu⟩

/-- Exact associated-graph decomposition isomorphism for any unified cycle `C` (`Part1.tex`, lines
622--659). -/
theorem assocGraph_unifiedCycle_iso (C : UnifiedCycle H) :
    Nonempty (assocGraph H ≃g
      SimpleGraph.cycleGraph C.n ⊕g
        graphCopies (cycleK2Count C) (SimpleGraph.pathGraph 2) ⊕g
        graphCopies (cycleP3Count C) (SimpleGraph.pathGraph 3)) := by
  classical
  have hcardK2 : Fintype.card (Σ i : Fin C.n, cycK2Pairs C i) = cycleK2Count C := by
    simp [Fintype.card_sigma, cycleK2Count_def, cycleK2StepCount_eq_cycPrev]
  have hcardP3 : Fintype.card (Σ j : Fin C.n, cycP3Parts C j) = cycleP3Count C := by
    simp [Fintype.card_sigma, cycleP3Count_def]
  let eK2 := Fintype.equivFinOfCardEq hcardK2; let eP3 := Fintype.equivFinOfCardEq hcardP3
  let eDom :
      (Fin C.n ⊕ (Σ i : Fin C.n, cycK2Pairs C i) × Fin 2) ⊕
          (Σ j : Fin C.n, cycP3Parts C j) × Fin 3 ≃
        (Fin C.n ⊕ Fin (cycleK2Count C) × Fin 2) ⊕ Fin (cycleP3Count C) × Fin 3 :=
    Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr eK2 (Equiv.refl _)))
      (Equiv.prodCongr eP3 (Equiv.refl _))
  let hbij : Function.Bijective (cycToSet C) := ⟨cycToSet_injective C, cycToSet_surjective C⟩
  let eVert :
      (Fin C.n ⊕ Fin (cycleK2Count C) × Fin 2) ⊕ Fin (cycleP3Count C) × Fin 3 ≃
        unifiedIndex H := eDom.symm.trans (Equiv.ofBijective (cycToSet C) hbij)
  let G_rhs := SimpleGraph.cycleGraph C.n ⊕g
    graphCopies (cycleK2Count C) (SimpleGraph.pathGraph 2) ⊕g
    graphCopies (cycleP3Count C) (SimpleGraph.pathGraph 3)
  have hedge_adj : ∀ (m : Fin C.n) {A B : Finset V}, Disjoint A B → A ∪ B = H.inc (C.edges m) →
      1 ≤ edgeMult H (A ∪ B) := fun m A B _ hun ↦ Nat.succ_le_of_lt <| by
    rw [← mem_distinctEdges_iff_edgeMult_pos, mem_distinctEdges_iff]
    exact ⟨C.edges m, C.edges_mem m, hun.symm⟩
  have h_adj_fwd : ∀ u v, G_rhs.Adj (eDom u) (eDom v) →
      (assocGraph H).Adj (cycToSet C u) (cycToSet C v) := by
    intro u v huv
    rw [assocGraph_adj_iff, partAdj_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
    refine ⟨(cycToSet C u).2, (cycToSet C v).2, ?_⟩
    rcases u with (j₁ | ⟨⟨i₁, Q₁⟩, b₁⟩) | ⟨⟨j₁, T₁⟩, b₁⟩ <;>
        rcases v with (j₂ | ⟨⟨i₂, Q₂⟩, b₂⟩) | ⟨⟨j₂, T₂⟩, b₂⟩ <;>
        simp only [eDom, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          Equiv.prodCongr_apply, Prod.map_apply, G_rhs, SimpleGraph.sum_adj] at huv
    · have hne : j₁ ≠ j₂ := (SimpleGraph.cycleGraph C.n).ne_of_adj huv
      refine ⟨C.parts_pairwise_disjoint hne, ?_⟩
      rcases eq_cycNext_or_cycPrev_of_cycleGraph_adj C.three_le_n huv with rfl | rfl
      · have hinc : C.parts (cycNext C.three_le_n j₂) ∪ C.parts j₂ =
            H.inc (C.edges (cycNext C.three_le_n j₂)) := by
          rw [cycInc, cycPrev_cycNext, Finset.union_comm]
        exact hinc ▸ hedge_adj (cycNext C.three_le_n j₂) (C.parts_pairwise_disjoint hne) hinc
      · have hinc : C.parts j₁ ∪ C.parts (cycNext C.three_le_n j₁) =
            H.inc (C.edges (cycNext C.three_le_n j₁)) := by rw [cycInc, cycPrev_cycNext]
        exact hinc ▸ hedge_adj (cycNext C.three_le_n j₁) (C.parts_pairwise_disjoint hne) hinc
    · simp only [graphCopies_adj, Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff] at huv
      rcases huv with ⟨⟨rfl, heqQ⟩, hpath⟩
      have hQ : Q₁ = Q₂ := eq_of_heq heqQ; subst hQ
      have hp := mixedComplRep_props (C.parts_nonempty (cycPrev C.three_le_n i₁))
        (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i₁)) Q₁
      rw [SimpleGraph.pathGraph_adj] at hpath
      fin_cases b₁ <;> fin_cases b₂ <;> simp at hpath
      · exact ⟨hp.2.2.1, hedge_adj i₁ hp.2.2.1 (hp.2.2.2.1.trans (cycInc C i₁).symm)⟩
      · exact ⟨hp.2.2.1.symm, hedge_adj i₁ hp.2.2.1.symm
          ((Finset.union_comm _ _).trans (hp.2.2.2.1.trans (cycInc C i₁).symm))⟩
    · simp only [graphCopies_adj, Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff] at huv
      rcases huv with ⟨⟨rfl, heqT⟩, hpath⟩
      have hT : T₁ = T₂ := eq_of_heq heqT; subst hT
      have hTp := mem_properNonemptySubsets_iff.mp T₁.2; rw [SimpleGraph.pathGraph_adj] at hpath
      have hd1 := C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n j₁)
      have hd2 := C.parts_pairwise_disjoint (cycNext_ne C.three_le_n j₁).symm
      have hincn : H.inc (C.edges (cycNext C.three_le_n j₁)) =
          C.parts j₁ ∪ C.parts (cycNext C.three_le_n j₁) := by rw [cycInc, cycPrev_cycNext]
      fin_cases b₁ <;> fin_cases b₂ <;> simp at hpath <;>
        dsimp [cycToSet] <;> rw [Subsingleton.elim (Classical.decEq V) inferInstance]
      · have hd : Disjoint (C.parts (cycPrev C.three_le_n j₁) ∪ (C.parts j₁ \ T₁.1)) T₁.1 :=
          Finset.disjoint_union_left.mpr ⟨hd1.mono_right hTp.2.subset, disjoint_sdiff_self_left⟩
        exact ⟨hd, hedge_adj j₁ hd (by
          rw [cycInc, Finset.union_assoc, Finset.sdiff_union_of_subset hTp.2.subset])⟩
      · have hd : Disjoint T₁.1 (C.parts (cycPrev C.three_le_n j₁) ∪ (C.parts j₁ \ T₁.1)) :=
          Finset.disjoint_union_right.mpr
            ⟨hd1.symm.mono_left hTp.2.subset, disjoint_sdiff_self_right⟩
        exact ⟨hd, hedge_adj j₁ hd (by
          rw [cycInc, Finset.union_left_comm, Finset.union_sdiff_of_subset hTp.2.subset])⟩
      · have hd : Disjoint T₁.1 ((C.parts j₁ \ T₁.1) ∪ C.parts (cycNext C.three_le_n j₁)) :=
          Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, hd2.mono_left hTp.2.subset⟩
        exact ⟨hd, hedge_adj (cycNext C.three_le_n j₁) hd (by
          rw [hincn, ← Finset.union_assoc, Finset.union_sdiff_of_subset hTp.2.subset])⟩
      · have hd : Disjoint ((C.parts j₁ \ T₁.1) ∪ C.parts (cycNext C.three_le_n j₁)) T₁.1 :=
          Finset.disjoint_union_left.mpr
            ⟨disjoint_sdiff_self_left, hd2.symm.mono_right hTp.2.subset⟩
        exact ⟨hd, hedge_adj (cycNext C.three_le_n j₁) hd (by
          rw [hincn, Finset.union_right_comm, Finset.sdiff_union_of_subset hTp.2.subset])⟩
  refine ⟨⟨eVert.symm, fun {A B} ↦ ?_⟩⟩
  have he_symm : ∀ w, eVert.symm (cycToSet C w) = eDom w := fun w ↦ by
    dsimp [eVert]
    change eDom ((Equiv.ofBijective (cycToSet C) hbij).symm
      ((Equiv.ofBijective (cycToSet C) hbij) w)) = eDom w
    rw [Equiv.symm_apply_apply]
  constructor
  · intro hadj; obtain ⟨u, rfl⟩ := cycToSet_surjective C A
    obtain ⟨v, rfl⟩ := cycToSet_surjective C B
    rw [he_symm u, he_symm v] at hadj; exact h_adj_fwd u v hadj
  · intro hadj; obtain ⟨hd, e, he, hinc_e⟩ := exists_edge_of_assocGraph_adj hadj
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hinc_e
    obtain ⟨m, rfl⟩ := C.edges_cover e he
    obtain ⟨u, v, rfl, rfl, hcase⟩ := cyc_pair_classify C m hd hinc_e.symm
    rw [he_symm u, he_symm v]
    rcases hcase with ⟨i₁, i₂, rfl, rfl, hadjC⟩ | ⟨i, Q, b₁, b₂, rfl, rfl, hne⟩ |
        ⟨j, T, b₁, b₂, rfl, rfl, hadjP⟩
    · simpa [eDom, G_rhs, SimpleGraph.sum_adj] using hadjC
    · have hadj2 : (SimpleGraph.pathGraph 2).Adj b₁ b₂ := by
        rw [SimpleGraph.pathGraph_adj]; fin_cases b₁ <;> fin_cases b₂ <;> simp at hne ⊢
      simpa [eDom, G_rhs, SimpleGraph.sum_adj, graphCopies_adj] using hadj2
    · simpa [eDom, G_rhs, SimpleGraph.sum_adj, graphCopies_adj] using hadjP

end CycleDecomposition

/-! ### 4. Theorem 7.1, Corollary 7.1, and Non-Graph Witness -/

section Theorem71AndCorollary71

variable {V E : Type*} {H : MultiHypergraph V E}

private lemma ne_pm_sqrt_two_of_sq_ne {x : ℝ} (h : x ^ 2 ≠ 2) :
    x ≠ Real.sqrt 2 ∧ x ≠ -Real.sqrt 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨fun heq ↦ h (by rw [heq, hsq]), fun heq ↦ h (by rw [heq, neg_sq, hsq])⟩

/-- **Theorem 7.1 (characteristic polynomial, `Part1.tex`, lines 602--619)**: unconditionally for
any unified cycle `C : UnifiedCycle H` over any commutative ring `R`,
`unifiedCharpoly R H = ((cycleGraph C.n).adjMatrix R).charpoly * (X^2 - 1)^t₁ * (X^3 - 2*X)^t₂`. -/
theorem unifiedCharpoly_unifiedCycle (C : UnifiedCycle H) (R : Type*) [CommRing R] :
    unifiedCharpoly R H =
      ((SimpleGraph.cycleGraph C.n).adjMatrix R).charpoly *
        (Polynomial.X ^ 2 - 1) ^ cycleK2Count C *
        (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ cycleP3Count C := by
  obtain ⟨e⟩ := assocGraph_unifiedCycle_iso C
  exact unifiedCharpoly_of_assocGraph_iso (isSimple_of_unifiedCycle C) e R

/-- **Theorem 7.1 (multiset spectrum, `Part1.tex`, lines 602--619)**: unconditionally for any
unified cycle `C : UnifiedCycle H`, `unifiedSpectrum H` decomposes as the multiset sum of the
cycle eigenvalues `2 cos(2π k / n)` (`k ∈ Icc 1 n`), `t₁` copies of `1` and `-1`, and `t₂` copies
of `0`, `√2`, and `-√2`. -/
theorem unifiedSpectrum_unifiedCycle (C : UnifiedCycle H) :
    unifiedSpectrum H =
      Multiset.map (fun k : ℕ ↦ 2 * Real.cos (2 * Real.pi * (k : ℝ) / (C.n : ℝ)))
          (Finset.Icc 1 C.n).val +
        Multiset.replicate (cycleK2Count C) 1 + Multiset.replicate (cycleK2Count C) (-1) +
        Multiset.replicate (cycleP3Count C) 0 + Multiset.replicate (cycleP3Count C) (Real.sqrt 2) +
        Multiset.replicate (cycleP3Count C) (-Real.sqrt 2) := by
  obtain ⟨e⟩ := assocGraph_unifiedCycle_iso C
  rw [unifiedSpectrum_of_assocGraph_iso (isSimple_of_unifiedCycle C) e,
    roots_charpoly_cycleGraph_eq_map_Icc C.three_le_n]

/-- Exact multiplicity of any `θ : ℝ` in `unifiedSpectrum H` for `C : UnifiedCycle H`. -/
theorem count_unifiedSpectrum_unifiedCycle (C : UnifiedCycle H) (θ : ℝ) :
    (unifiedSpectrum H).count θ =
      ((SimpleGraph.cycleGraph C.n).adjMatrix ℝ).charpoly.roots.count θ +
        (if θ = 1 ∨ θ = -1 then cycleK2Count C else 0) +
        (if θ = 0 ∨ θ = Real.sqrt 2 ∨ θ = -Real.sqrt 2 then cycleP3Count C else 0) := by
  obtain ⟨e⟩ := assocGraph_unifiedCycle_iso C
  exact count_unifiedSpectrum_of_assocGraph_iso (isSimple_of_unifiedCycle C) e θ

/-- **Theorem 7.1(i)**: every cycle eigenvalue `2 cos(2π k / n)` (`k ∈ Icc 1 n`) belongs to
`unifiedSpectrum H`. -/
theorem mem_unifiedSpectrum_unifiedCycle_cos (C : UnifiedCycle H) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 C.n) :
    2 * Real.cos (2 * Real.pi * (k : ℝ) / (C.n : ℝ)) ∈ unifiedSpectrum H := by
  rw [unifiedSpectrum_unifiedCycle C]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
    (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
      (Or.inl (Multiset.mem_map.mpr ⟨k, hk, rfl⟩))))))))))

/-- **Theorem 7.1(i)**: multiplicity of `2` in `unifiedSpectrum H` is `1`. -/
theorem count_unifiedSpectrum_unifiedCycle_two (C : UnifiedCycle H) :
    (unifiedSpectrum H).count 2 = 1 := by
  rw [count_unifiedSpectrum_unifiedCycle C,
    ← SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots,
    SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph_two C.three_le_n]
  have h := ne_pm_sqrt_two_of_sq_ne (show (2 : ℝ) ^ 2 ≠ 2 by norm_num)
  simp [h.1, h.2, show (2 : ℝ) ≠ 1 by norm_num, show (2 : ℝ) ≠ -1 by norm_num,
    show (2 : ℝ) ≠ 0 by norm_num]

/-- **Theorem 7.1(i)**: for even `n`, multiplicity of `-2` in `unifiedSpectrum H` is `1`. -/
theorem count_unifiedSpectrum_unifiedCycle_neg_two_of_even (C : UnifiedCycle H)
    (heven : Even C.n) : (unifiedSpectrum H).count (-2) = 1 := by
  rw [count_unifiedSpectrum_unifiedCycle C,
    ← SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots,
    SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph_neg_two_of_even C.three_le_n heven]
  have h := ne_pm_sqrt_two_of_sq_ne (show (-2 : ℝ) ^ 2 ≠ 2 by norm_num)
  simp [h.1, h.2, show (-2 : ℝ) ≠ 1 by norm_num, show (-2 : ℝ) ≠ -1 by norm_num,
    show (-2 : ℝ) ≠ 0 by norm_num]

/-- **Theorem 7.1(i)**: for odd `n`, `-2` does not occur in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedCycle_neg_two_of_odd (C : UnifiedCycle H) (hodd : Odd C.n) :
    (unifiedSpectrum H).count (-2) = 0 := by
  rw [count_unifiedSpectrum_unifiedCycle C,
    ← SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots,
    SimpleGraph.adjEuclideanEigenspace_cycleGraph_neg_two_of_odd C.three_le_n hodd, finrank_bot ℝ _]
  have h := ne_pm_sqrt_two_of_sq_ne (show (-2 : ℝ) ^ 2 ≠ 2 by norm_num)
  simp [h.1, h.2, show (-2 : ℝ) ≠ 1 by norm_num, show (-2 : ℝ) ≠ -1 by norm_num,
    show (-2 : ℝ) ≠ 0 by norm_num]

/-- **Theorem 7.1(i)**: for interior frequency `1 ≤ j`, `2 * j < C.n`, the cycle contributes `2`
to the multiplicity of `2 cos(2π j / n)` in `unifiedSpectrum H` (plus any `K_2`/`P_3` overlap). -/
theorem count_unifiedSpectrum_unifiedCycle_cos (C : UnifiedCycle H) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : 2 * j < C.n) :
    (unifiedSpectrum H).count (2 * Real.cos (2 * Real.pi * (j : ℝ) / (C.n : ℝ))) =
      2 +
        (if 2 * Real.cos (2 * Real.pi * (j : ℝ) / (C.n : ℝ)) = 1 ∨
            2 * Real.cos (2 * Real.pi * (j : ℝ) / (C.n : ℝ)) = -1 then cycleK2Count C else 0) +
        (if 2 * Real.cos (2 * Real.pi * (j : ℝ) / (C.n : ℝ)) = 0 ∨
            2 * Real.cos (2 * Real.pi * (j : ℝ) / (C.n : ℝ)) = Real.sqrt 2 ∨
            2 * Real.cos (2 * Real.pi * (j : ℝ) / (C.n : ℝ)) = -Real.sqrt 2
          then cycleP3Count C else 0) := by
  rw [count_unifiedSpectrum_unifiedCycle C,
    ← SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots,
    SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph_cos C.three_le_n hj1 hj2]

/-- **Theorem 7.1(ii)**: total multiplicity of `1` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedCycle_one (C : UnifiedCycle H) :
    (unifiedSpectrum H).count 1 =
      ((SimpleGraph.cycleGraph C.n).adjMatrix ℝ).charpoly.roots.count 1 + cycleK2Count C := by
  rw [count_unifiedSpectrum_unifiedCycle C]
  have h := ne_pm_sqrt_two_of_sq_ne (show (1 : ℝ) ^ 2 ≠ 2 by norm_num); simp [h.1, h.2]

/-- **Theorem 7.1(ii)**: total multiplicity of `-1` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedCycle_neg_one (C : UnifiedCycle H) :
    (unifiedSpectrum H).count (-1) =
      ((SimpleGraph.cycleGraph C.n).adjMatrix ℝ).charpoly.roots.count (-1) + cycleK2Count C := by
  rw [count_unifiedSpectrum_unifiedCycle C]
  have h := ne_pm_sqrt_two_of_sq_ne (show (-1 : ℝ) ^ 2 ≠ 2 by norm_num); simp [h.1, h.2]

/-- **Theorem 7.1(iii)**: total multiplicity of `0` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedCycle_zero (C : UnifiedCycle H) :
    (unifiedSpectrum H).count 0 =
      ((SimpleGraph.cycleGraph C.n).adjMatrix ℝ).charpoly.roots.count 0 + cycleP3Count C := by
  rw [count_unifiedSpectrum_unifiedCycle C]; simp

/-- **Theorem 7.1(iii)**: total multiplicity of `√2` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedCycle_sqrt_two (C : UnifiedCycle H) :
    (unifiedSpectrum H).count (Real.sqrt 2) =
      ((SimpleGraph.cycleGraph C.n).adjMatrix ℝ).charpoly.roots.count (Real.sqrt 2) +
        cycleP3Count C := by
  rw [count_unifiedSpectrum_unifiedCycle C]
  simp [(ne_pm_sqrt_two_of_sq_ne (show (1 : ℝ) ^ 2 ≠ 2 by norm_num)).1.symm,
    (ne_pm_sqrt_two_of_sq_ne (show (-1 : ℝ) ^ 2 ≠ 2 by norm_num)).1.symm]

/-- **Theorem 7.1(iii)**: total multiplicity of `-√2` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedCycle_neg_sqrt_two (C : UnifiedCycle H) :
    (unifiedSpectrum H).count (-Real.sqrt 2) =
      ((SimpleGraph.cycleGraph C.n).adjMatrix ℝ).charpoly.roots.count (-Real.sqrt 2) +
        cycleP3Count C := by
  rw [count_unifiedSpectrum_unifiedCycle C]
  simp [(ne_pm_sqrt_two_of_sq_ne (show (1 : ℝ) ^ 2 ≠ 2 by norm_num)).2.symm,
    (ne_pm_sqrt_two_of_sq_ne (show (-1 : ℝ) ^ 2 ≠ 2 by norm_num)).2.symm]

/-- **Corollary 7.1 (parameter identities and characteristic polynomial, `Part1.tex`, lines
664--687)**: for a `2r`-uniform unified cycle with `∀ i, #(C.parts i) = r` and `1 < r`, `H` is
`(2 * r)`-uniform, `cycleK2Count C = C.n * δ₁`, `cycleP3Count C = δ₂`, and `unifiedCharpoly R H`
factors with multiplicities `C.n * δ₁` and `δ₂`. -/
theorem unifiedCharpoly_uniform_unifiedCycle (C : UnifiedCycle H) {r : ℕ} (hr : 1 < r)
    (hunif : ∀ i : Fin C.n, #(C.parts i) = r) (R : Type*) [CommRing R] :
    let δ₁ := (∑ l₁ ∈ Finset.Ico 1 r, ∑ l₂ ∈ Finset.Ico 1 r, r.choose l₁ * r.choose l₂) / 2
    let δ₂ :=
      (C.n * (∑ j ∈ Finset.Ico 1 r, (2 * r).choose j + (2 * r).choose r / 2 - (δ₁ + 1))) / 2
    H.IsUniform (2 * r) ∧ cycleK2Count C = C.n * δ₁ ∧ cycleP3Count C = δ₂ ∧
      unifiedCharpoly R H =
        ((SimpleGraph.cycleGraph C.n).adjMatrix R).charpoly *
          (Polynomial.X ^ 2 - 1) ^ (C.n * δ₁) *
          (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ δ₂ := by
  classical
  intro δ₁ δ₂
  have hU : H.IsUniform (2 * r) := fun e he ↦ by
    obtain ⟨i, rfl⟩ := C.edges_cover e he
    rw [cycInc, Finset.card_union_of_disjoint
      (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i)), hunif _, hunif i]; omega
  have hk2 : cycleK2Count C = C.n * δ₁ := by
    rw [cycleK2Count_def]
    have hstep : ∀ i : Fin C.n, cycleK2StepCount C i = δ₁ := fun i ↦ by
      rw [cycleK2StepCount_eq_cycPrev, card_mixedComplPairs_eq_sum_choose (C.parts_nonempty _)
        (C.parts_nonempty i) (C.parts_pairwise_disjoint (cycPrev_ne C.three_le_n i)),
        hunif _, hunif i]
    simp [hstep]
  have hp3 : cycleP3Count C = δ₂ := by
    let S := ∑ j ∈ Finset.Ico 1 r, (2 * r).choose j + (2 * r).choose r / 2
    have hsum_e : ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) = C.n * S := by
      rw [Finset.sum_congr rfl fun e he ↦ card_twoPartitions_two_mul (by omega : 1 ≤ r) (hU e he),
        Finset.sum_const, smul_eq_mul]
      have hedge_card : #H.edges = C.n := (Finset.card_bij (fun i _ ↦ C.edges i)
        (fun i _ ↦ C.edges_mem i) (fun _ _ _ _ h ↦ C.edges_injective h)
        (fun e he ↦ let ⟨i, hi⟩ := C.edges_cover e he; ⟨i, Finset.mem_univ i, hi⟩)).symm.trans
        (by simp)
      rw [hedge_card]
    have hid := add_two_mul_cycleP3Count_eq C; rw [hsum_e, hk2] at hid
    have hn0 : 0 < C.n := by have := C.three_le_n; omega
    have hmul_eq : C.n * (δ₁ + 1) + 2 * cycleP3Count C = C.n * S := by linarith
    have hle : δ₁ + 1 ≤ S := Nat.le_of_mul_le_mul_left (Nat.le.intro hmul_eq) hn0
    have h2p : 2 * cycleP3Count C = C.n * (S - (δ₁ + 1)) := by rw [Nat.mul_sub_left_distrib]; omega
    dsimp [δ₂]; rw [← h2p]; omega
  refine ⟨hU, hk2, hp3, ?_⟩; rw [unifiedCharpoly_unifiedCycle C R, hk2, hp3]

/-- **Corollary 7.1 (multiset spectrum, `Part1.tex`, lines 664--687)**: for a `2r`-uniform
unified cycle with `∀ i, #(C.parts i) = r` (`1 < r`), `unifiedSpectrum H` decomposes with `K_2`
multiplicity `C.n * δ₁` and `P_3` multiplicity `δ₂`. -/
theorem unifiedSpectrum_uniform_unifiedCycle (C : UnifiedCycle H) {r : ℕ} (hr : 1 < r)
    (hunif : ∀ i : Fin C.n, #(C.parts i) = r) :
    let δ₁ := (∑ l₁ ∈ Finset.Ico 1 r, ∑ l₂ ∈ Finset.Ico 1 r, r.choose l₁ * r.choose l₂) / 2
    let δ₂ :=
      (C.n * (∑ j ∈ Finset.Ico 1 r, (2 * r).choose j + (2 * r).choose r / 2 - (δ₁ + 1))) / 2
    H.IsUniform (2 * r) ∧ cycleK2Count C = C.n * δ₁ ∧ cycleP3Count C = δ₂ ∧
      unifiedSpectrum H =
        Multiset.map (fun k : ℕ ↦ 2 * Real.cos (2 * Real.pi * (k : ℝ) / (C.n : ℝ)))
            (Finset.Icc 1 C.n).val +
          Multiset.replicate (C.n * δ₁) 1 + Multiset.replicate (C.n * δ₁) (-1) +
          Multiset.replicate δ₂ 0 + Multiset.replicate δ₂ (Real.sqrt 2) +
          Multiset.replicate δ₂ (-Real.sqrt 2) := by
  intro δ₁ δ₂; have h := unifiedCharpoly_uniform_unifiedCycle C hr hunif ℝ
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; rw [unifiedSpectrum_unifiedCycle C, h.2.1, h.2.2.1]

/-- Concrete non-graph `4`-uniform unified cycle of length `3` (`n = 3, r = 2`) on `Fin 6` with
parts `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
def nonGraphCycleWitness : MultiHypergraph (Fin 6) (Fin 3) where
  verts := Finset.univ; edges := Finset.univ
  inc | 0 => {4, 5, 0, 1} | 1 => {0, 1, 2, 3} | 2 => {2, 3, 4, 5}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := absurd (Finset.mem_univ e) he

lemma nonGraphCycleWitness_def :
    nonGraphCycleWitness.verts = Finset.univ ∧ nonGraphCycleWitness.edges = Finset.univ ∧
      nonGraphCycleWitness.inc 0 = {4, 5, 0, 1} ∧ nonGraphCycleWitness.inc 1 = {0, 1, 2, 3} ∧
      nonGraphCycleWitness.inc 2 = {2, 3, 4, 5} :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit `UnifiedCycle` witness structure for `nonGraphCycleWitness` (`n = 3, r = 2`). -/
def nonGraphCycleWitnessCycle : UnifiedCycle nonGraphCycleWitness where
  n := 3; three_le_n := le_rfl; parts := ![{0, 1}, {2, 3}, {4, 5}]
  parts_nonempty := fun i ↦ by fin_cases i <;> decide
  parts_pairwise_disjoint := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  edges := id; edges_injective := Function.injective_id
  edges_mem := fun _ ↦ Finset.mem_univ _; edges_cover := fun e _ ↦ ⟨e, rfl⟩
  inc_edges := fun i ↦ by
    rw [Subsingleton.elim (Classical.decEq (Fin 6)) inferInstance]; fin_cases i <;> decide
  verts_covered := fun v _ ↦ by
    fin_cases v <;>
      first | exact ⟨0, Finset.mem_univ _, by decide⟩ | exact ⟨1, Finset.mem_univ _, by decide⟩

/-- Joint non-vacuity witness on `nonGraphCycleWitness` (`n = 3, r = 2`) verifying simplicity,
non-graph `4`-uniformity, Theorem 7.1, Corollary 7.1 (`δ₁ = 2`, `t₁ = 6`, `δ₂ = 6`), and exact
eigenvalue multiplicities (including overlap at `-1` with total multiplicity `2 + 6 = 8`). -/
theorem nonGraphCycleWitness_spec :
    nonGraphCycleWitness.IsUniform 4 ∧ IsUnifiedCycle nonGraphCycleWitness ∧
      IsSimple nonGraphCycleWitness ∧ cycleK2Count nonGraphCycleWitnessCycle = 6 ∧
      cycleP3Count nonGraphCycleWitnessCycle = 6 ∧ eIndex nonGraphCycleWitness = 33 ∧
      unifiedCharpoly ℝ nonGraphCycleWitness =
        ((SimpleGraph.cycleGraph 3).adjMatrix ℝ).charpoly *
          (Polynomial.X ^ 2 - 1) ^ 6 * (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ 6 ∧
      (unifiedSpectrum nonGraphCycleWitness).count 2 = 1 ∧
      (unifiedSpectrum nonGraphCycleWitness).count (-1) = 8 ∧
      (unifiedSpectrum nonGraphCycleWitness).count 1 = 6 ∧
      (unifiedSpectrum nonGraphCycleWitness).count 0 = 6 ∧
      (unifiedSpectrum nonGraphCycleWitness).count (Real.sqrt 2) = 6 ∧
      (unifiedSpectrum nonGraphCycleWitness).count (-Real.sqrt 2) = 6 := by
  have hunif : ∀ i : Fin nonGraphCycleWitnessCycle.n, #(nonGraphCycleWitnessCycle.parts i) = 2 :=
    fun i ↦ by fin_cases i <;> rfl
  have hn : nonGraphCycleWitnessCycle.n = 3 := rfl
  have hcor := unifiedSpectrum_uniform_unifiedCycle nonGraphCycleWitnessCycle (r := 2) (by decide)
    hunif
  have hδ₁ : (∑ l₁ ∈ Finset.Ico 1 2, ∑ l₂ ∈ Finset.Ico 1 2,
      (2 : ℕ).choose l₁ * (2 : ℕ).choose l₂) / 2 = 2 := by decide
  have hδ₂ : (3 * (∑ j ∈ Finset.Ico 1 2, (4 : ℕ).choose j + (4 : ℕ).choose 2 / 2 - (2 + 1))) / 2 =
      6 := by decide
  have hk2 : cycleK2Count nonGraphCycleWitnessCycle = 6 := by
    have h := hcor.2.1; rwa [hn, hδ₁] at h
  have hp3 : cycleP3Count nonGraphCycleWitnessCycle = 6 := by
    have h := hcor.2.2.1; rwa [hn, hδ₁, hδ₂] at h
  have hchar : unifiedCharpoly ℝ nonGraphCycleWitness =
      ((SimpleGraph.cycleGraph 3).adjMatrix ℝ).charpoly *
        (Polynomial.X ^ 2 - 1) ^ 6 * (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ 6 := by
    have h := unifiedCharpoly_unifiedCycle nonGraphCycleWitnessCycle ℝ; rwa [hn, hk2, hp3] at h
  have he : eIndex nonGraphCycleWitness = 33 := by
    rw [← card_unifiedSpectrum, hcor.2.2.2, hn, hδ₁, hδ₂]; simp [Multiset.card_map]
  have hc3_roots : ((SimpleGraph.cycleGraph 3).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate 1 (2 : ℝ) + Multiset.replicate 2 (-1 : ℝ) := by
    rw [roots_charpoly_cycleGraph_eq_map_Icc (by decide : 3 ≤ 3),
      show (Finset.Icc 1 3).val = (1 ::ₘ 2 ::ₘ 3 ::ₘ 0) by decide,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
    have hcos1 : 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -1 := by
      rw [Nat.cast_one, Nat.cast_ofNat, mul_one, show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring,
        Real.cos_two_mul, Real.cos_pi_div_three]; norm_num
    have hcos2 : 2 * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -1 := by
      rw [Nat.cast_ofNat, Nat.cast_ofNat,
        show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * (Real.pi / 3) by ring,
        Real.cos_two_pi_sub, Real.cos_two_mul, Real.cos_pi_div_three]; norm_num
    have hcos3 : 2 * Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by
      rw [mul_div_cancel_right₀ _ (by norm_num : ((3 : ℕ) : ℝ) ≠ 0), Real.cos_two_pi, mul_one]
    rw [hcos1, hcos2, hcos3]
    exact (congrArg ((-1 : ℝ) ::ₘ ·) (Multiset.cons_swap (-1 : ℝ) (2 : ℝ) 0)).trans
      (Multiset.cons_swap (-1 : ℝ) (2 : ℝ) ({-1} : Multiset ℝ))
  have h2 := ne_pm_sqrt_two_of_sq_ne (show (2 : ℝ) ^ 2 ≠ 2 by norm_num)
  have hm1 := ne_pm_sqrt_two_of_sq_ne (show (-1 : ℝ) ^ 2 ≠ 2 by norm_num)
  refine ⟨hcor.1, nonempty_unifiedCycle_iff_isUnifiedCycle.mp ⟨nonGraphCycleWitnessCycle⟩,
    isSimple_of_unifiedCycle nonGraphCycleWitnessCycle, hk2, hp3, he, hchar,
    count_unifiedSpectrum_unifiedCycle_two nonGraphCycleWitnessCycle, ?_, ?_, ?_, ?_, ?_⟩
  · have h := count_unifiedSpectrum_unifiedCycle_neg_one nonGraphCycleWitnessCycle
    rw [hn, hk2, hc3_roots] at h; rw [h]; norm_num [Multiset.count_replicate]
  · have h := count_unifiedSpectrum_unifiedCycle_one nonGraphCycleWitnessCycle
    rw [hn, hk2, hc3_roots] at h; rw [h]; norm_num [Multiset.count_replicate]
  · have h := count_unifiedSpectrum_unifiedCycle_zero nonGraphCycleWitnessCycle
    rw [hn, hp3, hc3_roots] at h; rw [h]; norm_num [Multiset.count_replicate]
  · have h := count_unifiedSpectrum_unifiedCycle_sqrt_two nonGraphCycleWitnessCycle
    rw [hn, hp3, hc3_roots] at h; rw [h]; simp only [Multiset.count_add, Multiset.count_replicate]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2.1, ite_eq_right_iff.mpr fun h ↦ absurd h hm1.1]
  · have h := count_unifiedSpectrum_unifiedCycle_neg_sqrt_two nonGraphCycleWitnessCycle
    rw [hn, hp3, hc3_roots] at h; rw [h]; simp only [Multiset.count_add, Multiset.count_replicate]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2.2, ite_eq_right_iff.mpr fun h ↦ absurd h hm1.2]

end Theorem71AndCorollary71

end Papers.arxiv_2411_07214
