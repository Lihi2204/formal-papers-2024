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

public import Papers.arxiv_2411_07214.ExactWalks
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra

import PaperLib.Combinatorics.SimpleGraph.Spectrum
import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues

/-!
# Berge Paths/Cycles, Note 5.1, and Shared Section 7 Spectral Helpers

Formalizes:
1. **Berge paths and cycles (`Part1.tex`, lines 81--86, 315)**: `IsBergePath`, `IsBergeCycle`, the
   literal transcription `IsBergeCycleLiteral` (with closing condition `v_{t-1}, v_0 ∈ e₁`), proofs
   `IsUnifiedPath.isBergePath` and `IsUnifiedCycle.isBergeCycle`, and the counterexample
   `bergeCycle_literal_l86_counterexample` on $K_3$ showing that the literal line-86 index `e₁`
   fails for $3$-cycles.
2. **Hypergraph isomorphism and Note 5.1 (`Part1.tex`, lines 337--340)**: `IsHypergraphIso`,
   non-isomorphic length-$2$ unified paths `note5_1_path1` and `note5_1_path2`, and non-isomorphic
   length-$3$ unified cycles `note5_1_cycle1` and `note5_1_cycle2`.
3. **Shared combinatorial and spectral graph helpers for Section 7 (`Part1.tex`, lines 599--743)**:
   `properNonemptySubsets`, `mixedComplPairs` (and its exact cardinality / binomial-sum formulas),
   `graphCopies` and its characteristic polynomial/root decompositions, cycle-graph multiset roots
   `roots_charpoly_cycleGraph_eq_map_Icc`, uniform `2r`-edge partition counts, and characteristic
   polynomial / multiset-spectrum / multiplicity bridges from associated-graph decompositions
   (used by `UnifiedCycleThm` for Theorem 7.1 / Corollary 7.1 and `UnifiedPathSpectrum` for
   Theorem 7.2 / Corollary 7.2).

All results are proved in Lean with standard axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`):
  - Section 2 (`\label{sec2}`, lines 81--86): Berge paths and cycles
  - Section 5 (`\label{sec5}`, lines 315, 337--340): unified paths/cycles are Berge paths/cycles,
    Note 5.1
  - Section 7 (`\label{sec7}`, lines 599--743): shared spectral and partition-counting lemmas

## Formalization Notes

- **Section 2, Berge cycle definition (`Part1.tex`, line 86)**: writes `$v_{t-1}, v_0 \in e_1$`
  instead of `$v_{t-1}, v_0 \in e_t$` in the closing condition for `$v_0, e_1, \dots, v_{t-1},
  e_t, v_0$`. On $K_3$ (`ofSimpleGraph (⊤ : SimpleGraph (Fin 3))`), any arrangement would force
  all three distinct vertices $v_0, v_1, v_2$ into the size-$2$ edge $e_1$, a contradiction
  (`bergeCycle_literal_l86_counterexample`).
-/

public section

open scoped Finset BigOperators Polynomial Matrix

namespace Papers.arxiv_2411_07214

/-! ### 1. Berge Paths, Berge Cycles, and Line-86 Erratum -/

section BergePathsAndCycles

variable {V E : Type*}

/-- A multi-hypergraph `H` is a *(Berge) path* (`Part1.tex`, lines 81--83) if there exist
`1 ≤ t`, pairwise distinct vertices `v : Fin (t + 1) → V` in `H.verts`, and pairwise distinct
active edges `e : Fin t → E` covering `H.edges` with `v i.castSucc, v i.succ ∈ H.inc (e i)`. -/
def IsBergePath (H : MultiHypergraph V E) : Prop :=
  ∃ (t : ℕ) (_ht : 1 ≤ t) (v : Fin (t + 1) → V) (e : Fin t → E),
    Function.Injective v ∧ Function.Injective e ∧
      (∀ i : Fin (t + 1), v i ∈ H.verts) ∧
      (∀ i : Fin t, e i ∈ H.edges) ∧
      (∀ x ∈ H.edges, ∃ i : Fin t, e i = x) ∧
      (∀ i : Fin t, v i.castSucc ∈ H.inc (e i) ∧ v i.succ ∈ H.inc (e i))

lemma isBergePath_def (H : MultiHypergraph V E) :
    IsBergePath H =
      ∃ (t : ℕ) (_ht : 1 ≤ t) (v : Fin (t + 1) → V) (e : Fin t → E),
        Function.Injective v ∧ Function.Injective e ∧
          (∀ i : Fin (t + 1), v i ∈ H.verts) ∧
          (∀ i : Fin t, e i ∈ H.edges) ∧
          (∀ x ∈ H.edges, ∃ i : Fin t, e i = x) ∧
          (∀ i : Fin t, v i.castSucc ∈ H.inc (e i) ∧ v i.succ ∈ H.inc (e i)) := by rfl

/-- A multi-hypergraph `H` is a *(Berge) cycle* (`Part1.tex`, lines 83--86, with the closing edge
index repaired from `e₁` to `eₜ`) if there exist `2 ≤ t`, pairwise distinct vertices
`v : Fin t → V` in `H.verts`, and pairwise distinct active edges `e : Fin t → E` covering
`H.edges` such that `v i, v ⟨(i.val + 1) % t, _⟩ ∈ H.inc (e i)` for all `i : Fin t`. -/
def IsBergeCycle (H : MultiHypergraph V E) : Prop :=
  ∃ (t : ℕ) (_ht : 2 ≤ t) (v : Fin t → V) (e : Fin t → E),
    Function.Injective v ∧ Function.Injective e ∧
      (∀ i : Fin t, v i ∈ H.verts) ∧
      (∀ i : Fin t, e i ∈ H.edges) ∧
      (∀ x ∈ H.edges, ∃ i : Fin t, e i = x) ∧
      (∀ i : Fin t,
        v i ∈ H.inc (e i) ∧
        v ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ∈
          H.inc (e i))

lemma isBergeCycle_def (H : MultiHypergraph V E) :
    IsBergeCycle H =
      ∃ (t : ℕ) (_ht : 2 ≤ t) (v : Fin t → V) (e : Fin t → E),
        Function.Injective v ∧ Function.Injective e ∧
          (∀ i : Fin t, v i ∈ H.verts) ∧
          (∀ i : Fin t, e i ∈ H.edges) ∧
          (∀ x ∈ H.edges, ∃ i : Fin t, e i = x) ∧
          (∀ i : Fin t,
            v i ∈ H.inc (e i) ∧
            v ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ∈
              H.inc (e i)) := by rfl

/-- Literal transcription of the cycle definition in `Part1.tex`, lines 83--86, where the closing
condition literally writes `v_{t-1}, v_0 ∈ e₁` (i.e. `e 0` in `0`-based indexing). -/
def IsBergeCycleLiteral (H : MultiHypergraph V E) : Prop :=
  ∃ (t : ℕ) (ht : 2 ≤ t) (v : Fin t → V) (e : Fin t → E),
    Function.Injective v ∧ Function.Injective e ∧
      (∀ i : Fin t, v i ∈ H.verts) ∧
      (∀ i : Fin t, e i ∈ H.edges) ∧
      (∀ x ∈ H.edges, ∃ i : Fin t, e i = x) ∧
      (∀ (i : ℕ) (hi : i + 1 < t),
        v ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ H.inc (e ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        v ⟨i + 1, hi⟩ ∈ H.inc (e ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
      (v ⟨t - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∈ H.inc (e ⟨0, by omega⟩) ∧
       v ⟨0, by omega⟩ ∈ H.inc (e ⟨0, by omega⟩))

lemma isBergeCycleLiteral_def (H : MultiHypergraph V E) :
    IsBergeCycleLiteral H =
      ∃ (t : ℕ) (ht : 2 ≤ t) (v : Fin t → V) (e : Fin t → E),
        Function.Injective v ∧ Function.Injective e ∧
          (∀ i : Fin t, v i ∈ H.verts) ∧
          (∀ i : Fin t, e i ∈ H.edges) ∧
          (∀ x ∈ H.edges, ∃ i : Fin t, e i = x) ∧
          (∀ (i : ℕ) (hi : i + 1 < t),
            v ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ H.inc (e ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            v ⟨i + 1, hi⟩ ∈ H.inc (e ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
          (v ⟨t - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∈ H.inc (e ⟨0, by omega⟩) ∧
           v ⟨0, by omega⟩ ∈ H.inc (e ⟨0, by omega⟩)) := by rfl

lemma step_disjoint_union_of_exactWalk {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} (w : ExactWalk H S S') {i : ℕ} (hi : i < w.length) :
    ∃ A B : Finset V, A = (w.parts[i]'(by rw [ExactWalk.length_parts]; omega)).1 ∧
      B = (w.parts[i + 1]'(by rw [ExactWalk.length_parts]; omega)).1 ∧
      Disjoint A B ∧
      (let _ := Classical.decEq V; A ∪ B) = H.inc (w.edgeList[i]'(by
        rw [ExactWalk.length_edgeList]; exact hi)) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons S₀ S₁ S₂ e₀ he₀ hd₀ hu₀ rest ih =>
    cases i with
    | zero =>
      refine ⟨S₀.1, S₁.1, rfl, ?_, hd₀, hu₀⟩
      cases rest <;> rfl
    | succ m =>
      exact ih (Nat.lt_of_succ_lt_succ hi)

/-- Every unified path is a Berge path (`Part1.tex`, line 315). -/
theorem IsUnifiedPath.isBergePath {H : MultiHypergraph V E} (hH : IsUnifiedPath H) :
    IsBergePath H := by
  classical
  rcases hH with ⟨S, S', w, hlen, _, hpw, hnd, hedges, _⟩
  let t := w.length
  have ht1 : 1 ≤ t := by omega
  have hpart_ne : ∀ i : Fin (t + 1),
      (w.parts[i.val]'(by rw [ExactWalk.length_parts]; exact i.isLt)).1.Nonempty := fun i ↦
    nonempty_of_mem_unifiedIndex
      (w.parts[i.val]'(by rw [ExactWalk.length_parts]; exact i.isLt)).2
  let v : Fin (t + 1) → V := fun i ↦ Classical.choose (hpart_ne i)
  have hv_mem : ∀ i : Fin (t + 1),
      v i ∈ (w.parts[i.val]'(by rw [ExactWalk.length_parts]; exact i.isLt)).1 :=
    fun i ↦ Classical.choose_spec (hpart_ne i)
  let e : Fin t → E := fun i ↦ w.edgeList[i.val]'(by rw [ExactWalk.length_edgeList]; exact i.isLt)
  refine ⟨t, ht1, v, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hij_nat : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    have hdisj : Disjoint
        (w.parts[i.val]'(by rw [ExactWalk.length_parts]; exact i.isLt)).1
        (w.parts[j.val]'(by rw [ExactWalk.length_parts]; exact j.isLt)).1 := by
      rcases lt_or_gt_of_ne hij_nat with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw i.val j.val
          (by rw [ExactWalk.length_parts]; exact i.isLt)
          (by rw [ExactWalk.length_parts]; exact j.isLt) hlt
      · exact (List.pairwise_iff_getElem.mp hpw j.val i.val
          (by rw [ExactWalk.length_parts]; exact j.isLt)
          (by rw [ExactWalk.length_parts]; exact i.isLt) hgt).symm
    exact Finset.disjoint_left.mp hdisj (hv_mem i) (hij ▸ hv_mem j)
  · intro i j hij
    exact Fin.ext ((hnd.getElem_inj_iff
      (hi := by rw [ExactWalk.length_edgeList]; exact i.isLt)
      (hj := by rw [ExactWalk.length_edgeList]; exact j.isLt)).mp hij)
  · intro i
    exact subset_verts_of_mem_unifiedIndex
      (w.parts[i.val]'(by rw [ExactWalk.length_parts]; exact i.isLt)).2 (hv_mem i)
  · intro i
    exact (hedges (e i)).mp (List.getElem_mem _)
  · intro x hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((hedges x).mpr hx)
    rw [ExactWalk.length_edgeList] at hk
    exact ⟨⟨k, hk⟩, hkx⟩
  · intro i
    obtain ⟨A, B, hA, hB, _, hun⟩ := step_disjoint_union_of_exactWalk w i.isLt
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hun
    refine ⟨?_, ?_⟩
    · rw [← hun, hA]; exact Finset.subset_union_left (hv_mem i.castSucc)
    · rw [← hun, hB]; exact Finset.subset_union_right (hv_mem i.succ)

lemma exactWalk_parts_getElem_zero {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') :
    w.parts[0]'(by rw [ExactWalk.length_parts]; exact Nat.succ_pos _) = S := by
  cases w <;> rfl

lemma exactWalk_parts_getElem_length {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') :
    w.parts[w.length]'(by rw [ExactWalk.length_parts]; exact Nat.lt_succ_self _) = S' := by
  induction w with
  | nil => rfl
  | cons _ _ _ _ r ih => simpa using ih

lemma exactWalk_parts_tail_pairwise_disjoint_take {H : MultiHypergraph V E}
    {S : unifiedIndex H} {w : ExactWalk H S S} (hlen : 1 ≤ w.length)
    (hpw : w.parts.tail.Pairwise (fun A B ↦ Disjoint A.1 B.1))
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hij : i ≠ j) :
    Disjoint (w.parts[i]'(by rw [ExactWalk.length_parts]; omega)).1
      (w.parts[j]'(by rw [ExactWalk.length_parts]; omega)).1 := by
  have hlen_tail : w.parts.tail.length = w.length := by
    rw [List.length_tail, ExactWalk.length_parts, Nat.add_sub_cancel]
  have hget_tail : ∀ k : ℕ, (hk : k < w.length) →
      w.parts.tail[k]'(by rw [hlen_tail]; exact hk) =
        w.parts[k + 1]'(by rw [ExactWalk.length_parts]; omega) := by
    intro k hk
    cases w with
    | nil => simp at hlen
    | cons _ _ _ _ r => rfl
  have hpair_tail : ∀ a b : ℕ, (ha : a < w.length) → (hb : b < w.length) → a ≠ b →
      Disjoint (w.parts[a + 1]'(by rw [ExactWalk.length_parts]; omega)).1
        (w.parts[b + 1]'(by rw [ExactWalk.length_parts]; omega)).1 := by
    intro a b ha hb hab
    rw [← hget_tail a ha, ← hget_tail b hb]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw a b
        (by rw [hlen_tail]; exact ha) (by rw [hlen_tail]; exact hb) hlt
    · exact (List.pairwise_iff_getElem.mp hpw b a
        (by rw [hlen_tail]; exact hb) (by rw [hlen_tail]; exact ha) hgt).symm
  have h0 : (w.parts[0]'(by rw [ExactWalk.length_parts]; omega)).1 = S.1 :=
    congrArg Subtype.val (exactWalk_parts_getElem_zero w)
  have hlenS : S.1 = (w.parts[w.length]'(by rw [ExactWalk.length_parts]; omega)).1 :=
    congrArg Subtype.val (exactWalk_parts_getElem_length w).symm
  rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
  · exact (hij rfl).elim
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [h0, hlenS]
    obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := ⟨w.length - 1, by omega⟩
    have hdisj := hpair_tail m b (by omega) (by omega) (by omega)
    simpa [hm] using hdisj
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [h0, hlenS]
    obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := ⟨w.length - 1, by omega⟩
    have hdisj := hpair_tail a m (by omega) (by omega) (by omega)
    simpa [hm] using hdisj
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    exact hpair_tail a b (by omega) (by omega) (by omega)

/-- Every unified cycle is a Berge cycle (`Part1.tex`, line 315). -/
theorem IsUnifiedCycle.isBergeCycle {H : MultiHypergraph V E} (hH : IsUnifiedCycle H) :
    IsBergeCycle H := by
  classical
  rcases hH with ⟨S, w, hcyc, hpw, hnd, hedges, _⟩
  let t := w.length
  have ht3 : 3 ≤ t := hcyc.three_le_length
  have ht2 : 2 ≤ t := by omega
  have hpart_ne : ∀ i : Fin t,
      (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).1.Nonempty := fun i ↦
    nonempty_of_mem_unifiedIndex
      (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).2
  let v : Fin t → V := fun i ↦ Classical.choose (hpart_ne i)
  have hv_mem : ∀ i : Fin t,
      v i ∈ (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).1 :=
    fun i ↦ Classical.choose_spec (hpart_ne i)
  let e : Fin t → E := fun i ↦ w.edgeList[i.val]'(by rw [ExactWalk.length_edgeList]; exact i.isLt)
  refine ⟨t, ht2, v, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hdisj := exactWalk_parts_tail_pairwise_disjoint_take (by omega) hpw i.isLt j.isLt
      (fun h ↦ hne (Fin.ext h))
    exact Finset.disjoint_left.mp hdisj (hv_mem i) (hij ▸ hv_mem j)
  · intro i j hij
    exact Fin.ext ((hnd.getElem_inj_iff
      (hi := by rw [ExactWalk.length_edgeList]; exact i.isLt)
      (hj := by rw [ExactWalk.length_edgeList]; exact j.isLt)).mp hij)
  · intro i
    exact subset_verts_of_mem_unifiedIndex
      (w.parts[i.val]'(by rw [ExactWalk.length_parts]; omega)).2 (hv_mem i)
  · intro i
    exact (hedges (e i)).mp (List.getElem_mem _)
  · intro x hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((hedges x).mpr hx)
    rw [ExactWalk.length_edgeList] at hk
    exact ⟨⟨k, hk⟩, hkx⟩
  · intro i
    obtain ⟨A, B, hA, hB, _, hun⟩ := step_disjoint_union_of_exactWalk w i.isLt
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hun
    have hfirst : v i ∈ A := hA ▸ hv_mem i
    have hsnd : v ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ ∈ B := by
      by_cases hilast : i.val + 1 < t
      · have hmod : (i.val + 1) % t = i.val + 1 := Nat.mod_eq_of_lt hilast
        have hBeq : B = (w.parts[(i.val + 1) % t]'(by
            rw [ExactWalk.length_parts]; exact Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega)))).1 := by
          rw [hB]; congr 2; exact hmod.symm
        exact hBeq ▸ hv_mem ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
      · have hilast_eq : i.val + 1 = t := by omega
        have hmod : (i.val + 1) % t = 0 := by rw [hilast_eq, Nat.mod_self]
        have hB_t : B = (w.parts[t]'(by rw [ExactWalk.length_parts]; omega)).1 := by
          rw [hB]; congr 2
        have hB_S : B = S.1 := hB_t.trans (congrArg Subtype.val (exactWalk_parts_getElem_length w))
        have hidx0 : (⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = ⟨0, by omega⟩ :=
          Fin.ext hmod
        have h0S : (w.parts[0]'(by rw [ExactWalk.length_parts]; omega)).1 = S.1 :=
          congrArg Subtype.val (exactWalk_parts_getElem_zero w)
        have hv0 : v ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ ∈ S.1 := by
          rw [hidx0, ← h0S]
          exact hv_mem ⟨0, by omega⟩
        exact hB_S ▸ hv0
    refine ⟨?_, ?_⟩
    · rw [← hun]; exact Finset.subset_union_left hfirst
    · rw [← hun]; exact Finset.subset_union_right hsnd

private lemma isUnifiedCycle_of_three_parts [DecidableEq V]
    {H : MultiHypergraph V E} (P₀ P₁ P₂ : Finset V) (e₀ e₁ e₂ : E)
    (hne₀ : P₀.Nonempty) (hne₁ : P₁.Nonempty) (hne₂ : P₂.Nonempty)
    (hd₀₁ : Disjoint P₀ P₁) (hd₁₂ : Disjoint P₁ P₂) (hd₂₀ : Disjoint P₂ P₀)
    (he₀ : e₀ ∈ H.edges) (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges)
    (he₀₁ : e₀ ≠ e₁) (he₁₂ : e₁ ≠ e₂) (he₂₀ : e₂ ≠ e₀)
    (hu₀ : P₀ ∪ P₁ = H.inc e₀) (hu₁ : P₁ ∪ P₂ = H.inc e₁) (hu₂ : P₂ ∪ P₀ = H.inc e₂)
    (hedges : ∀ e ∈ H.edges, e = e₀ ∨ e = e₁ ∨ e = e₂)
    (hverts : ∀ v ∈ H.verts, ∃ e ∈ H.edges, v ∈ H.inc e) :
    IsUnifiedCycle H := by
  have hm0 : P₀ ∈ unifiedIndex H := mem_unifiedIndex_iff.mpr <|
    Or.inr ⟨e₀, he₀, hne₀, Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [← hu₀]; exact Finset.subset_union_left, fun h ↦ by
        obtain ⟨x, hx⟩ := hne₁
        have hx0 : x ∈ P₀ := h.symm ▸ (hu₀ ▸ Finset.subset_union_right hx)
        exact Finset.disjoint_left.mp hd₀₁ hx0 hx⟩⟩
  have hm1 : P₁ ∈ unifiedIndex H := mem_unifiedIndex_iff.mpr <|
    Or.inr ⟨e₁, he₁, hne₁, Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [← hu₁]; exact Finset.subset_union_left, fun h ↦ by
        obtain ⟨x, hx⟩ := hne₂
        have hx1 : x ∈ P₁ := h.symm ▸ (hu₁ ▸ Finset.subset_union_right hx)
        exact Finset.disjoint_left.mp hd₁₂ hx1 hx⟩⟩
  have hm2 : P₂ ∈ unifiedIndex H := mem_unifiedIndex_iff.mpr <|
    Or.inr ⟨e₂, he₂, hne₂, Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [← hu₂]; exact Finset.subset_union_left, fun h ↦ by
        obtain ⟨x, hx⟩ := hne₀
        have hx2 : x ∈ P₂ := h.symm ▸ (hu₂ ▸ Finset.subset_union_right hx)
        exact Finset.disjoint_left.mp hd₂₀ hx2 hx⟩⟩
  let S₀ : unifiedIndex H := ⟨P₀, hm0⟩
  let S₁ : unifiedIndex H := ⟨P₁, hm1⟩
  let S₂ : unifiedIndex H := ⟨P₂, hm2⟩
  let w : ExactWalk H S₀ S₀ :=
    @ExactWalk.consOfUnion _ _ H S₀ S₁ S₀ _ e₀ he₀ hd₀₁ hu₀
      (@ExactWalk.consOfUnion _ _ H S₁ S₂ S₀ _ e₁ he₁ hd₁₂ hu₁
        (@ExactWalk.consOfUnion _ _ H S₂ S₀ S₀ _ e₂ he₂ hd₂₀ hu₂ ExactWalk.nil))
  have hne_01 : S₀ ≠ S₁ := fun h ↦ by
    obtain ⟨x, hx⟩ := hne₀
    have heq : P₀ = P₁ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hd₀₁ hx (heq ▸ hx)
  have hne_12 : S₁ ≠ S₂ := fun h ↦ by
    obtain ⟨x, hx⟩ := hne₁
    have heq : P₁ = P₂ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hd₁₂ hx (heq ▸ hx)
  have hne_20 : S₂ ≠ S₀ := fun h ↦ by
    obtain ⟨x, hx⟩ := hne₂
    have heq : P₂ = P₀ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hd₂₀ hx (heq ▸ hx)
  have hparts_tail : w.parts.tail = [S₁, S₂, S₀] := rfl
  have hedges_list : w.edgeList = [e₀, e₁, e₂] := rfl
  refine ⟨S₀, w, ⟨?_, ?_⟩, ?_, ?_, ?_, hverts⟩
  · classical
    rw [hedges_list]
    have hdedup : ([e₀, e₁, e₂] : List E).dedup = [e₀, e₁, e₂] :=
      List.Nodup.dedup (by simp [he₀₁, he₁₂, he₂₀.symm])
    simp [hdedup]
  · rw [hparts_tail]
    simp [hne_12, hne_01.symm, hne_20]
  · rw [hparts_tail]
    exact List.Pairwise.cons (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hd₁₂
        · exact hd₀₁.symm)
      (List.Pairwise.cons (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl
        exact hd₂₀) (List.Pairwise.cons (by simp) List.Pairwise.nil))
  · rw [hedges_list]
    simp [he₀₁, he₁₂, he₂₀.symm]
  · intro e
    rw [hedges_list, List.mem_cons, List.mem_cons, List.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl) <;> assumption
    · exact hedges e

private lemma isUnifiedPath_of_three_parts [DecidableEq V]
    {H : MultiHypergraph V E} (P₀ P₁ P₂ : Finset V) (e₀ e₁ : E)
    (hne₀ : P₀.Nonempty) (hne₁ : P₁.Nonempty) (hne₂ : P₂.Nonempty)
    (hd₀₁ : Disjoint P₀ P₁) (hd₀₂ : Disjoint P₀ P₂) (hd₁₂ : Disjoint P₁ P₂)
    (he₀ : e₀ ∈ H.edges) (he₁ : e₁ ∈ H.edges) (he₀₁ : e₀ ≠ e₁)
    (hu₀ : P₀ ∪ P₁ = H.inc e₀) (hu₁ : P₁ ∪ P₂ = H.inc e₁)
    (hedges : ∀ e ∈ H.edges, e = e₀ ∨ e = e₁)
    (hverts : ∀ v ∈ H.verts, ∃ e ∈ H.edges, v ∈ H.inc e) :
    IsUnifiedPath H := by
  have hm0 : P₀ ∈ unifiedIndex H := mem_unifiedIndex_iff.mpr <|
    Or.inr ⟨e₀, he₀, hne₀, Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [← hu₀]; exact Finset.subset_union_left, fun h ↦ by
        obtain ⟨x, hx⟩ := hne₁
        have hx0 : x ∈ P₀ := h.symm ▸ (hu₀ ▸ Finset.subset_union_right hx)
        exact Finset.disjoint_left.mp hd₀₁ hx0 hx⟩⟩
  have hm1 : P₁ ∈ unifiedIndex H := mem_unifiedIndex_iff.mpr <|
    Or.inr ⟨e₀, he₀, hne₁, Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [← hu₀]; exact Finset.subset_union_right, fun h ↦ by
        obtain ⟨x, hx⟩ := hne₀
        have hx1 : x ∈ P₁ := h.symm ▸ (hu₀ ▸ Finset.subset_union_left hx)
        exact Finset.disjoint_left.mp hd₀₁ hx hx1⟩⟩
  have hm2 : P₂ ∈ unifiedIndex H := mem_unifiedIndex_iff.mpr <|
    Or.inr ⟨e₁, he₁, hne₂, Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [← hu₁]; exact Finset.subset_union_right, fun h ↦ by
        obtain ⟨x, hx⟩ := hne₁
        have hx2 : x ∈ P₂ := h.symm ▸ (hu₁ ▸ Finset.subset_union_left hx)
        exact Finset.disjoint_left.mp hd₁₂ hx hx2⟩⟩
  let S₀ : unifiedIndex H := ⟨P₀, hm0⟩
  let S₁ : unifiedIndex H := ⟨P₁, hm1⟩
  let S₂ : unifiedIndex H := ⟨P₂, hm2⟩
  let w : ExactWalk H S₀ S₂ :=
    @ExactWalk.consOfUnion _ _ H S₀ S₁ S₂ _ e₀ he₀ hd₀₁ hu₀
      (@ExactWalk.consOfUnion _ _ H S₁ S₂ S₂ _ e₁ he₁ hd₁₂ hu₁ ExactWalk.nil)
  have hne_01 : S₀ ≠ S₁ := fun h ↦ by
    obtain ⟨x, hx⟩ := hne₀
    have heq : P₀ = P₁ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hd₀₁ hx (heq ▸ hx)
  have hne_02 : S₀ ≠ S₂ := fun h ↦ by
    obtain ⟨x, hx⟩ := hne₀
    have heq : P₀ = P₂ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hd₀₂ hx (heq ▸ hx)
  have hne_12 : S₁ ≠ S₂ := fun h ↦ by
    obtain ⟨x, hx⟩ := hne₁
    have heq : P₁ = P₂ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hd₁₂ hx (heq ▸ hx)
  have hparts : w.parts = [S₀, S₁, S₂] := rfl
  have hedges_list : w.edgeList = [e₀, e₁] := rfl
  refine ⟨S₀, S₂, w, by simp [w], ?_, ?_, ?_, ?_, hverts⟩
  · rw [ExactWalk.isExactPath_def, hparts]
    simp [hne_01, hne_02, hne_12]
  · rw [hparts]
    exact List.Pairwise.cons (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hd₀₁
        · exact hd₀₂)
      (List.Pairwise.cons (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl
        exact hd₁₂) (List.Pairwise.cons (by simp) List.Pairwise.nil))
  · rw [hedges_list]
    simp [he₀₁]
  · intro e
    rw [hedges_list, List.mem_cons, List.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> assumption
    · exact hedges e

/-- **Line-86 Berge-cycle counterexample (`Part1.tex`, line 86)**: the complete graph `K₃` on
`Fin 3` (viewed as `ofSimpleGraph (⊤ : SimpleGraph (Fin 3))`) is a unified cycle (hence a
repaired Berge cycle), yet it does NOT satisfy `IsBergeCycleLiteral`, because the literal closing
condition `v_{t-1}, v_0 ∈ e₁` forces all three distinct vertices `v₀, v₁, v₂` into the size-`2`
edge `e₁`. -/
theorem bergeCycle_literal_l86_counterexample :
    let K₃ := ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    IsUnifiedCycle K₃ ∧ IsBergeCycle K₃ ∧ ¬ IsBergeCycleLiteral K₃ := by
  intro K₃
  have he01 : s((0 : Fin 3), 1) ∈ K₃.edges :=
    (mem_edges_ofSimpleGraph_iff _ _).mpr (by decide)
  have he12 : s((1 : Fin 3), 2) ∈ K₃.edges :=
    (mem_edges_ofSimpleGraph_iff _ _).mpr (by decide)
  have he20 : s((2 : Fin 3), 0) ∈ K₃.edges :=
    (mem_edges_ofSimpleGraph_iff _ _).mpr (by decide)
  have hu01 : ({0} : Finset (Fin 3)) ∪ {1} = K₃.inc s(0, 1) := by
    rw [inc_ofSimpleGraph_of_mem
      (by decide : s((0 : Fin 3), 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet)]
    ext x; fin_cases x <;> simp
  have hu12 : ({1} : Finset (Fin 3)) ∪ {2} = K₃.inc s(1, 2) := by
    rw [inc_ofSimpleGraph_of_mem
      (by decide : s((1 : Fin 3), 2) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet)]
    ext x; fin_cases x <;> simp
  have hu20 : ({2} : Finset (Fin 3)) ∪ {0} = K₃.inc s(2, 0) := by
    rw [inc_ofSimpleGraph_of_mem
      (by decide : s((2 : Fin 3), 0) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet)]
    ext x; fin_cases x <;> simp
  have hcyc : IsUnifiedCycle K₃ := by
    refine isUnifiedCycle_of_three_parts {0} {1} {2} s(0, 1) s(1, 2) s(2, 0)
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      he01 he12 he20 (by decide) (by decide) (by decide) hu01 hu12 hu20 ?_ ?_
    · intro e he
      rw [mem_edges_ofSimpleGraph_iff] at he
      induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    · intro v _
      fin_cases v
      · exact ⟨s(0, 1), he01, by rw [← hu01]; simp⟩
      · exact ⟨s(0, 1), he01, by rw [← hu01]; simp⟩
      · exact ⟨s(1, 2), he12, by rw [← hu12]; simp⟩
  refine ⟨hcyc, hcyc.isBergeCycle, ?_⟩
  rintro ⟨t, ht, v, e, hv_inj, he_inj, _, he_mem, he_cov, hstep, hclose⟩
  have ht_le : t ≤ 3 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective v hv_inj
  have ht_ge : 3 ≤ t := by
    have hsub : K₃.edges = {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := by
      ext x
      induction x using Sym2.ind with | _ a b =>
      simp only [K₃, mem_edges_ofSimpleGraph_iff, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
    have hcard_edges : #K₃.edges = 3 := by rw [hsub]; decide
    have himg : K₃.edges ⊆ Finset.univ.image e := fun x hx ↦
      let ⟨i, hi⟩ := he_cov x hx
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hle := Finset.card_le_card himg
    rw [hcard_edges] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  have ht3 : t = 3 := by omega
  subst ht3
  have hv0 : v 0 ∈ K₃.inc (e 0) := (hstep 0 (by decide)).1
  have hv1 : v 1 ∈ K₃.inc (e 0) := (hstep 0 (by decide)).2
  have hv2 : v 2 ∈ K₃.inc (e 0) := hclose.1
  have hsub : ({v 0, v 1, v 2} : Finset (Fin 3)) ⊆ K₃.inc (e 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : #({v 0, v 1, v 2} : Finset (Fin 3)) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h ↦ absurd (hv_inj h) (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact absurd (hv_inj h) (by decide)
  have hcard_inc : #(K₃.inc (e 0)) = 2 := by
    have heG : e 0 ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet :=
      (mem_edges_ofSimpleGraph_iff _ _).mp (he_mem 0)
    rw [inc_ofSimpleGraph_of_mem heG]
    convert Sym2.card_toFinset_of_not_isDiag _
      ((⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet heG)
  have hle3 : 3 ≤ 2 := by
    calc 3 = #({v 0, v 1, v 2} : Finset (Fin 3)) := hcard3.symm
      _ ≤ #(K₃.inc (e 0)) := Finset.card_le_card hsub
      _ = 2 := hcard_inc
  omega

end BergePathsAndCycles

/-! ### 2. Hypergraph Isomorphism and Note 5.1 -/

section Note51

/-- Two multi-hypergraphs `H₁` and `H₂` are *isomorphic* if there exist bijections
`φ : H₁.verts ≃ H₂.verts` and `ψ : H₁.edges ≃ H₂.edges` preserving incidence. -/
def IsHypergraphIso {V₁ E₁ V₂ E₂ : Type*}
    (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂) : Prop :=
  ∃ (φ : H₁.verts ≃ H₂.verts) (ψ : H₁.edges ≃ H₂.edges),
    ∀ (e : H₁.edges) (v : H₁.verts), v.1 ∈ H₁.inc e.1 ↔ (φ v).1 ∈ H₂.inc (ψ e).1

lemma isHypergraphIso_def {V₁ E₁ V₂ E₂ : Type*}
    (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂) :
    IsHypergraphIso H₁ H₂ =
      ∃ (φ : H₁.verts ≃ H₂.verts) (ψ : H₁.edges ≃ H₂.edges),
        ∀ (e : H₁.edges) (v : H₁.verts), v.1 ∈ H₁.inc e.1 ↔ (φ v).1 ∈ H₂.inc (ψ e).1 := by
  rfl

lemma IsHypergraphIso.card_verts_eq {V₁ E₁ V₂ E₂ : Type*}
    {H₁ : MultiHypergraph V₁ E₁} {H₂ : MultiHypergraph V₂ E₂}
    (h : IsHypergraphIso H₁ H₂) : #H₁.verts = #H₂.verts := by
  rcases h with ⟨φ, -, -⟩
  rw [← Fintype.card_coe H₁.verts, ← Fintype.card_coe H₂.verts]
  exact Fintype.card_congr φ

/-- First length-`2` unified path of Note 5.1 (`Part1.tex`, line 338): parts `{0}`, `{1, 2}`,
`{3, 4}` on `Fin 5` (`5` vertices, `2` edges). -/
def note5_1_path1 : MultiHypergraph (Fin 5) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2}
    | 1 => {1, 2, 3, 4}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := absurd (Finset.mem_univ e) he

@[simp] lemma note5_1_path1_verts : note5_1_path1.verts = Finset.univ := by rfl
@[simp] lemma note5_1_path1_edges : note5_1_path1.edges = Finset.univ := by rfl
@[simp] lemma note5_1_path1_inc_zero : note5_1_path1.inc 0 = {0, 1, 2} := by rfl
@[simp] lemma note5_1_path1_inc_one : note5_1_path1.inc 1 = {1, 2, 3, 4} := by rfl

/-- Second length-`2` unified path of Note 5.1 (`Part1.tex`, line 338): parts `{0, 1}`, `{2, 3}`,
`{4, 5, 6}` on `Fin 7` (`7` vertices, `2` edges). -/
def note5_1_path2 : MultiHypergraph (Fin 7) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2, 3}
    | 1 => {2, 3, 4, 5, 6}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := absurd (Finset.mem_univ e) he

/-- First length-`3` unified cycle of Note 5.1 (`Part1.tex`, line 339): `K₃` on `Fin 3` with
parts `{0}`, `{1}`, `{2}`. -/
def note5_1_cycle1 : MultiHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2, 0}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := absurd (Finset.mem_univ e) he

/-- Second length-`3` unified cycle of Note 5.1 (`Part1.tex`, line 339): unified cycle on `Fin 4`
with parts `{0}`, `{1}`, `{2, 3}`. -/
def note5_1_cycle2 : MultiHypergraph (Fin 4) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1}
    | 1 => {1, 2, 3}
    | 2 => {2, 3, 0}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := absurd (Finset.mem_univ e) he

/-- Note 5.1 (`Part1.tex`, lines 337--340): `note5_1_path1` and `note5_1_path2` are both length-`2`
unified paths, yet are non-isomorphic (`#verts` are `5` vs `7`). -/
theorem note5_1_nonisomorphic_unifiedPaths :
    IsUnifiedPath note5_1_path1 ∧ IsUnifiedPath note5_1_path2 ∧
      ¬ IsHypergraphIso note5_1_path1 note5_1_path2 := by
  have hp1 : IsUnifiedPath note5_1_path1 := by
    refine isUnifiedPath_of_three_parts {0} {1, 2} {3, 4} 0 1
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
      (by decide) (by decide) ?_ ?_
    · intro e _; fin_cases e <;> simp
    · intro v _; fin_cases v
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨1, Finset.mem_univ _, by simp⟩
      · exact ⟨1, Finset.mem_univ _, by simp⟩
  have hp2 : IsUnifiedPath note5_1_path2 := by
    refine isUnifiedPath_of_three_parts {0, 1} {2, 3} {4, 5, 6} 0 1
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
      (by decide) (by decide) ?_ ?_
    · intro e _; fin_cases e <;> simp
    · intro v _; dsimp [note5_1_path2]; fin_cases v
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨1, Finset.mem_univ _, by simp⟩
      · exact ⟨1, Finset.mem_univ _, by simp⟩
      · exact ⟨1, Finset.mem_univ _, by simp⟩
  refine ⟨hp1, hp2, fun h ↦ ?_⟩
  have hc := h.card_verts_eq
  simp [note5_1_path1, note5_1_path2] at hc

/-- Note 5.1 (`Part1.tex`, lines 339--340): `note5_1_cycle1` and `note5_1_cycle2` are both
length-`3` unified cycles, yet are non-isomorphic (`#verts` are `3` vs `4`). -/
theorem note5_1_nonisomorphic_unifiedCycles :
    IsUnifiedCycle note5_1_cycle1 ∧ IsUnifiedCycle note5_1_cycle2 ∧
      ¬ IsHypergraphIso note5_1_cycle1 note5_1_cycle2 := by
  have hc1 : IsUnifiedCycle note5_1_cycle1 := by
    refine isUnifiedCycle_of_three_parts {0} {1} {2} 0 1 2
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
    · intro e _; fin_cases e <;> simp
    · intro v _; dsimp [note5_1_cycle1]; fin_cases v
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨1, Finset.mem_univ _, by simp⟩
  have hc2 : IsUnifiedCycle note5_1_cycle2 := by
    refine isUnifiedCycle_of_three_parts {0} {1} {2, 3} 0 1 2
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
    · intro e _; fin_cases e <;> simp
    · intro v _; dsimp [note5_1_cycle2]; fin_cases v
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · exact ⟨1, Finset.mem_univ _, by simp⟩
      · exact ⟨1, Finset.mem_univ _, by simp⟩
  refine ⟨hc1, hc2, fun h ↦ ?_⟩
  have hc := h.card_verts_eq
  simp [note5_1_cycle1, note5_1_cycle2] at hc

end Note51

/-! ### 3. Shared Combinatorial and Spectral Graph Helpers -/

section SharedHelpers

variable {V : Type*}

/-- The finset of proper nonempty subsets of `S : Finset V`. -/
noncomputable def properNonemptySubsets (S : Finset V) : Finset (Finset V) :=
  @Finset.erase (Finset V) (Classical.decEq _)
    (@Finset.erase (Finset V) (Classical.decEq _) S.powerset ∅) S

lemma properNonemptySubsets_def (S : Finset V) :
    properNonemptySubsets S =
      @Finset.erase (Finset V) (Classical.decEq _)
        (@Finset.erase (Finset V) (Classical.decEq _) S.powerset ∅) S := by rfl

@[simp, grind =]
lemma mem_properNonemptySubsets_iff {S T : Finset V} :
    T ∈ properNonemptySubsets S ↔ T.Nonempty ∧ T ⊂ S := by
  classical
  rw [properNonemptySubsets_def, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance,
    Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset, Finset.ssubset_iff_subset_ne,
    Finset.nonempty_iff_ne_empty]
  tauto

@[simp, grind =]
theorem card_properNonemptySubsets {S : Finset V} (hS : S.Nonempty) :
    #(properNonemptySubsets S) = 2 ^ #S - 2 := by
  classical
  rw [properNonemptySubsets_def, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hS.ne_empty, Finset.mem_powerset_self S⟩),
    Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset]
  omega

theorem card_properNonemptySubsets_eq_sum_choose {S : Finset V} (hS : S.Nonempty) :
    #(properNonemptySubsets S) = ∑ l ∈ Finset.Ico 1 #S, (#S).choose l := by
  rw [card_properNonemptySubsets hS]
  have hpos : 0 < #S := Finset.card_pos.mpr hS
  have hsum := Nat.sum_range_choose (#S)
  rw [Finset.sum_range_succ, Nat.choose_self, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hpos] at hsum
  simp only [Nat.zero_add, Nat.choose_zero_right] at hsum
  omega

/-- The finset of unordered pairs `{A₁ ∪ A₂, (S₁ \ A₁) ∪ (S₂ \ A₂)}` of complementary mixed
proper subsets across two sets `S₁, S₂`. -/
noncomputable def mixedComplPairs (S₁ S₂ : Finset V) : Finset (Finset (Finset V)) :=
  let _ := Classical.decEq V
  let _ := Classical.decEq (Finset V)
  let _ := Classical.decEq (Finset (Finset V))
  (properNonemptySubsets S₁ ×ˢ properNonemptySubsets S₂).image
    fun p ↦ {p.1 ∪ p.2, (S₁ \ p.1) ∪ (S₂ \ p.2)}

lemma mixedComplPairs_def (S₁ S₂ : Finset V) :
    mixedComplPairs S₁ S₂ =
      let _ := Classical.decEq V
      let _ := Classical.decEq (Finset V)
      let _ := Classical.decEq (Finset (Finset V))
      (properNonemptySubsets S₁ ×ˢ properNonemptySubsets S₂).image
        fun p ↦ {p.1 ∪ p.2, (S₁ \ p.1) ∪ (S₂ \ p.2)} := by rfl

lemma mem_mixedComplPairs_iff [DecidableEq V]
    {S₁ S₂ : Finset V} {P : Finset (Finset V)} :
    P ∈ mixedComplPairs S₁ S₂ ↔
      ∃ A₁ ∈ properNonemptySubsets S₁, ∃ A₂ ∈ properNonemptySubsets S₂,
        P = {A₁ ∪ A₂, (S₁ \ A₁) ∪ (S₂ \ A₂)} := by
  rw [mixedComplPairs_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rw [← h]
    ext S
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl)
    · left; ext x; simp
    · right; ext x; simp
    · left; ext x; simp
    · right; ext x; simp
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨a, b, ⟨ha, hb⟩, ?_⟩
    rw [h]
    ext S
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl)
    · left; ext x; simp
    · right; ext x; simp
    · left; ext x; simp
    · right; ext x; simp

lemma disjoint_union_eq_union_and_eq [DecidableEq V] {S₁ S₂ X₁ X₂ Y₁ Y₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hX₁ : X₁ ⊆ S₁) (hX₂ : X₂ ⊆ S₂) (hY₁ : Y₁ ⊆ S₁) (hY₂ : Y₂ ⊆ S₂)
    (hun : X₁ ∪ X₂ = Y₁ ∪ Y₂) : X₁ = Y₁ ∧ X₂ = Y₂ := by
  refine ⟨?_, ?_⟩
  · ext x; constructor <;> intro hx
    · exact (Finset.mem_union.mp (hun ▸ Finset.mem_union_left _ hx)).elim id fun hx₂ ↦
        (Finset.disjoint_left.mp hdisj (hX₁ hx) (hY₂ hx₂)).elim
    · exact (Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_left _ hx)).elim id fun hx₂ ↦
        (Finset.disjoint_left.mp hdisj (hY₁ hx) (hX₂ hx₂)).elim
  · ext x; constructor <;> intro hx
    · exact (Finset.mem_union.mp (hun ▸ Finset.mem_union_right _ hx)).elim (fun hx₁ ↦
        (Finset.disjoint_left.mp hdisj (hY₁ hx₁) (hX₂ hx)).elim) id
    · exact (Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_right _ hx)).elim (fun hx₁ ↦
        (Finset.disjoint_left.mp hdisj (hX₁ hx₁) (hY₂ hx)).elim) id

theorem two_mul_card_mixedComplPairs {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    2 * #(mixedComplPairs S₁ S₂) = (2 ^ #S₁ - 2) * (2 ^ #S₂ - 2) := by
  classical
  have hm_empty : ¬ S₁.Nonempty ∨ ¬ S₂.Nonempty → mixedComplPairs S₁ S₂ = ∅ := by
    intro hne
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rcases mem_mixedComplPairs_iff.mp hP with ⟨A₁, hA₁, A₂, hA₂, _⟩
    rcases mem_properNonemptySubsets_iff.mp hA₁ with ⟨hA₁ne, hA₁sub⟩
    rcases mem_properNonemptySubsets_iff.mp hA₂ with ⟨hA₂ne, hA₂sub⟩
    rcases hne with h1n | h2n
    · exact h1n (hA₁ne.mono hA₁sub.subset)
    · exact h2n (hA₂ne.mono hA₂sub.subset)
  by_cases h1 : S₁.Nonempty <;> by_cases h2 : S₂.Nonempty
  · set T := properNonemptySubsets S₁ ×ˢ properNonemptySubsets S₂
    let f : Finset V × Finset V → Finset (Finset V) :=
      fun p ↦ {p.1 ∪ p.2, (S₁ \ p.1) ∪ (S₂ \ p.2)}
    have himg : mixedComplPairs S₁ S₂ = T.image f := by
      ext P
      rw [mem_mixedComplPairs_iff, Finset.mem_image]
      simp only [T, f, Finset.mem_product, Prod.exists, eq_comm]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩,
        fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩
    have hfib : ∀ P ∈ T.image f, #(T.filter fun p ↦ f p = P) = 2 := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨⟨A₁, A₂⟩, hpT, rfl⟩
      rcases Finset.mem_product.mp hpT with ⟨hA₁, hA₂⟩
      rcases mem_properNonemptySubsets_iff.mp hA₁ with ⟨hA₁ne, hA₁sub⟩
      rcases mem_properNonemptySubsets_iff.mp hA₂ with ⟨hA₂ne, hA₂sub⟩
      have hB₁ : S₁ \ A₁ ∈ properNonemptySubsets S₁ := mem_properNonemptySubsets_iff.mpr
        ⟨Finset.sdiff_nonempty.mpr hA₁sub.not_subset,
         Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ by
           obtain ⟨x, hx⟩ := hA₁ne
           exact Finset.disjoint_left.mp Finset.disjoint_sdiff hx (h ▸ hA₁sub.subset hx)⟩⟩
      have hB₂ : S₂ \ A₂ ∈ properNonemptySubsets S₂ := mem_properNonemptySubsets_iff.mpr
        ⟨Finset.sdiff_nonempty.mpr hA₂sub.not_subset,
         Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ by
           obtain ⟨x, hx⟩ := hA₂ne
           exact Finset.disjoint_left.mp Finset.disjoint_sdiff hx (h ▸ hA₂sub.subset hx)⟩⟩
      have hp_comp : (S₁ \ A₁, S₂ \ A₂) ∈ T := Finset.mem_product.mpr ⟨hB₁, hB₂⟩
      have hne_pair : (A₁, A₂) ≠ (S₁ \ A₁, S₂ \ A₂) := fun h ↦ by
        obtain ⟨x, hx⟩ := hA₁ne
        have h1eq : A₁ = S₁ \ A₁ := congrArg Prod.fst h
        exact (Finset.mem_sdiff.mp (h1eq ▸ hx)).2 hx
      have hfilt : T.filter (fun p ↦ f p = f (A₁, A₂)) = {(A₁, A₂), (S₁ \ A₁, S₂ \ A₂)} := by
        ext ⟨X₁, X₂⟩
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hpX, hfeq⟩
          rcases Finset.mem_product.mp hpX with ⟨hX₁, hX₂⟩
          rcases mem_properNonemptySubsets_iff.mp hX₁ with ⟨_, hX₁sub⟩
          rcases mem_properNonemptySubsets_iff.mp hX₂ with ⟨_, hX₂sub⟩
          have hmem : X₁ ∪ X₂ ∈ f (A₁, A₂) := hfeq ▸ Finset.mem_insert_self _ _
          simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with heq | heq
          · left; obtain ⟨rfl, rfl⟩ := disjoint_union_eq_union_and_eq hdisj hX₁sub.subset
              hX₂sub.subset hA₁sub.subset hA₂sub.subset heq; rfl
          · right; obtain ⟨rfl, rfl⟩ := disjoint_union_eq_union_and_eq hdisj hX₁sub.subset
              hX₂sub.subset Finset.sdiff_subset Finset.sdiff_subset heq; rfl
        · rintro (h | h) <;> rw [h]
          · exact ⟨hpT, rfl⟩
          · refine ⟨hp_comp, ?_⟩
            dsimp [f]
            rw [Finset.sdiff_sdiff_eq_self hA₁sub.subset, Finset.sdiff_sdiff_eq_self hA₂sub.subset,
              Finset.pair_comm]
      rw [hfilt, Finset.card_pair hne_pair]
    have hsum : #T = ∑ P ∈ T.image f, #(T.filter fun p ↦ f p = P) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := f)
        (fun p hp ↦ Finset.mem_image_of_mem f hp) (fun _ ↦ 1)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
    rw [himg, mul_comm, ← hsum]
    simp [T, Finset.card_product, card_properNonemptySubsets h1, card_properNonemptySubsets h2]
  · rw [hm_empty (Or.inr h2), Finset.not_nonempty_iff_eq_empty.mp h2]
    simp
  · rw [hm_empty (Or.inl h1), Finset.not_nonempty_iff_eq_empty.mp h1]
    simp
  · rw [hm_empty (Or.inl h1), Finset.not_nonempty_iff_eq_empty.mp h1]
    simp

theorem card_mixedComplPairs {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    #(mixedComplPairs S₁ S₂) = ((2 ^ #S₁ - 2) * (2 ^ #S₂ - 2)) / 2 := by
  have h := two_mul_card_mixedComplPairs hdisj
  omega

theorem card_mixedComplPairs_eq_sum_choose {S₁ S₂ : Finset V}
    (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) (hdisj : Disjoint S₁ S₂) :
    #(mixedComplPairs S₁ S₂) =
      (∑ l₁ ∈ Finset.Ico 1 #S₁, ∑ l₂ ∈ Finset.Ico 1 #S₂,
        (#S₁).choose l₁ * (#S₂).choose l₂) / 2 := by
  rw [card_mixedComplPairs hdisj, ← card_properNonemptySubsets h1, ← card_properNonemptySubsets h2,
    card_properNonemptySubsets_eq_sum_choose h1, card_properNonemptySubsets_eq_sum_choose h2,
    Finset.sum_mul_sum]

theorem two_mul_add_one_add_card_mixedComplPairs {S₁ S₂ : Finset V}
    (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) (hdisj : Disjoint S₁ S₂) :
    1 + #(properNonemptySubsets S₁) + #(properNonemptySubsets S₂) +
        #(mixedComplPairs S₁ S₂) =
      let _ := Classical.decEq V
      #(twoPartitions (S₁ ∪ S₂)) := by
  classical
  rw [Subsingleton.elim (Classical.decEq V) inferInstance,
    card_twoPartitions (S₁ ∪ S₂) (h1.mono Finset.subset_union_left),
    Finset.card_union_of_disjoint hdisj, card_properNonemptySubsets h1,
    card_properNonemptySubsets h2, card_mixedComplPairs hdisj]
  have ha : 1 ≤ #S₁ := Finset.card_pos.mpr h1
  have hb : 1 ≤ #S₂ := Finset.card_pos.mpr h2
  obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ha)
  obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hb)
  rw [ha', hb']
  have hpow : 2 ^ (a' + 1 + (b' + 1) - 1) = 2 * 2 ^ a' * 2 ^ b' := by
    rw [show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega, pow_succ', pow_add, mul_assoc]
  have hp1 : 2 ^ (a' + 1) = 2 * 2 ^ a' := pow_succ' 2 a'
  have hp2 : 2 ^ (b' + 1) = 2 * 2 ^ b' := pow_succ' 2 b'
  have hm : (2 ^ (a' + 1) - 2) * (2 ^ (b' + 1) - 2) =
      2 * (2 * (2 ^ a' - 1) * (2 ^ b' - 1)) := by
    rw [hp1, hp2]
    have h1ge : 1 ≤ 2 ^ a' := Nat.one_le_two_pow
    have h2ge : 1 ≤ 2 ^ b' := Nat.one_le_two_pow
    zify [h1ge, h2ge, show 2 ≤ 2 * 2 ^ a' by omega, show 2 ≤ 2 * 2 ^ b' by omega]
    ring
  rw [hm, Nat.mul_div_right _ (by decide), hpow, hp1, hp2]
  have h1ge : 1 ≤ 2 ^ a' := Nat.one_le_two_pow
  have h2ge : 1 ≤ 2 ^ b' := Nat.one_le_two_pow
  have hprod : 1 ≤ 2 * 2 ^ a' * 2 ^ b' := Nat.succ_le_of_lt (mul_pos (by omega) h2ge)
  zify [h1ge, h2ge, hprod, show 2 ≤ 2 * 2 ^ a' by omega, show 2 ≤ 2 * 2 ^ b' by omega]
  ring

/-- Disjoint union of `m` copies of a simple graph `G` on vertex type `Fin m × W`. -/
def graphCopies (m : ℕ) {W : Type*} (G : SimpleGraph W) : SimpleGraph (Fin m × W) where
  Adj u v := u.1 = v.1 ∧ G.Adj u.2 v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.2⟩

lemma graphCopies_def (m : ℕ) {W : Type*} (G : SimpleGraph W) :
    graphCopies m G =
      { Adj := fun u v ↦ u.1 = v.1 ∧ G.Adj u.2 v.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.irrefl h.2⟩ } := by rfl

@[simp, grind =]
lemma graphCopies_adj {m : ℕ} {W : Type*} {G : SimpleGraph W} {u v : Fin m × W} :
    (graphCopies m G).Adj u v ↔ u.1 = v.1 ∧ G.Adj u.2 v.2 := Iff.rfl

instance instDecidableRelGraphCopiesAdj (m : ℕ) {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] : DecidableRel (graphCopies m G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ G.Adj u.2 v.2))

theorem charpoly_adjMatrix_graphCopies (R : Type*) [CommRing R] (m : ℕ) {W : Type*}
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    ((graphCopies m G).adjMatrix R).charpoly = (G.adjMatrix R).charpoly ^ m := by
  let e : Fin m × W ≃ Σ _ : Fin m, W :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ (p.1, p.2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hmat :
      ((graphCopies m G).adjMatrix R).reindex e e =
        Matrix.blockDiagonal' (fun _ : Fin m ↦ G.adjMatrix R) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp [e, Matrix.blockDiagonal'_apply_eq, SimpleGraph.adjMatrix_apply]
    · simp [e, Matrix.blockDiagonal'_apply_ne, hij, SimpleGraph.adjMatrix_apply]
  rw [← Matrix.charpoly_reindex e ((graphCopies m G).adjMatrix R), hmat,
    Matrix.charpoly_blockDiagonal', Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem charpoly_adjMatrix_pathGraph_three (R : Type*) [CommRing R] :
    ((SimpleGraph.pathGraph 3).adjMatrix R).charpoly = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two R 1,
    SimpleGraph.charpoly_adjMatrix_pathGraph_two R,
    SimpleGraph.charpoly_adjMatrix_pathGraph_one R]
  ring

theorem roots_charpoly_pathGraph_two_pow (m : ℕ) :
    ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ m).roots =
      Multiset.replicate m 1 + Multiset.replicate m (-1) := by
  have hfac : (Polynomial.X ^ 2 - 1 : ℝ[X]) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    simp [Polynomial.C_neg]; ring
  have h1 : (Polynomial.X - Polynomial.C (1 : ℝ) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have h2 : (Polynomial.X - Polynomial.C (-1 : ℝ) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero (-1)
  rw [hfac, mul_pow, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero m h1) (pow_ne_zero m h2)),
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.nsmul_singleton]

theorem roots_charpoly_pathGraph_three_pow (m : ℕ) :
    ((Polynomial.X ^ 3 - 2 * Polynomial.X : ℝ[X]) ^ m).roots =
      Multiset.replicate m 0 + Multiset.replicate m (Real.sqrt 2) +
        Multiset.replicate m (-Real.sqrt 2) := by
  have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2c : (Polynomial.C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat Polynomial.C 2
  have hfac : (Polynomial.X ^ 3 - 2 * Polynomial.X : ℝ[X]) =
      Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
    calc (Polynomial.X ^ 3 - 2 * Polynomial.X : ℝ[X])
        = Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) := by
          rw [h2c]; ring
      _ = Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C ((Real.sqrt 2) ^ 2)) := by rw [hsq]
      _ = Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
          rw [Polynomial.C_pow, Polynomial.C_neg]; ring
  have h0 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have h1 : (Polynomial.X - Polynomial.C (Real.sqrt 2) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X - Polynomial.C (-Real.sqrt 2) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  rw [hfac, mul_pow, mul_pow,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero m h0) (pow_ne_zero m h1))
      (pow_ne_zero m h2)),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero m h0) (pow_ne_zero m h1)),
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton, Multiset.nsmul_singleton]

theorem roots_charpoly_cycleGraph_eq_map_fin {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun k : Fin n ↦ 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))
        Finset.univ.val := by
  have hcos_eq : ∀ k : Fin n,
      2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq n k : ℝ) / (n : ℝ)) =
        2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
    intro k
    rw [SimpleGraph.cycleFourierFreq_apply]
    split_ifs with h
    · rfl
    · have hklt : k.val ≤ n := k.isLt.le
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * Real.pi * ((n - k.val : ℕ) : ℝ) / (n : ℝ) =
          2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hklt]; field_simp [hn_ne]
      rw [harg, Real.cos_two_pi_sub]
  ext θ
  rw [← SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_roots,
    SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph hn, Multiset.count_map]
  simp_rw [hcos_eq]
  have heq : (Finset.univ.filter fun a : Fin n ↦
      2 * Real.cos (2 * Real.pi * (a.val : ℝ) / (n : ℝ)) = θ) =
      Finset.univ.filter fun a : Fin n ↦
        θ = 2 * Real.cos (2 * Real.pi * (a.val : ℝ) / (n : ℝ)) := by
    ext a; simp only [Finset.mem_filter, eq_comm]
  rw [heq]; rfl

theorem roots_charpoly_cycleGraph_eq_map_Icc {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun k : ℕ ↦ 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))
        (Finset.Icc 1 n).val := by
  rw [roots_charpoly_cycleGraph_eq_map_fin hn]
  let f : Fin n → ℕ := fun k ↦ if k.val = 0 then n else k.val
  have hf_mem : ∀ k ∈ (Finset.univ : Finset (Fin n)), f k ∈ Finset.Icc 1 n := by
    intro k _
    dsimp [f]
    split_ifs with hk0
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, k.isLt.le⟩
  have hf_inj : ∀ k₁ ∈ (Finset.univ : Finset (Fin n)),
      ∀ k₂ ∈ (Finset.univ : Finset (Fin n)), f k₁ = f k₂ → k₁ = k₂ := by
    intro k₁ _ k₂ _ heq
    dsimp [f] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · have := k₂.isLt; omega
    · have := k₁.isLt; omega
    · exact Fin.ext heq
  have hf_surj : ∀ m ∈ Finset.Icc 1 n, ∃ k ∈ (Finset.univ : Finset (Fin n)), f k = m := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    by_cases hmeq : m = n
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [f, hmeq]⟩
    · exact ⟨⟨m, by omega⟩, Finset.mem_univ _, by simp [f, show m ≠ 0 by omega]⟩
  have himg : (Finset.Icc 1 n) = Finset.univ.image f := by
    ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hm ↦ let ⟨k, _, hk⟩ := hf_surj m hm; ⟨k, hk⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ hf_mem k (Finset.mem_univ k)⟩
  rw [himg, Finset.image_val_of_injOn (fun a ha b hb h ↦ hf_inj a ha b hb h), Multiset.map_map]
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  dsimp [Function.comp_def, f]
  split_ifs with hk0
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel_right₀ _ hn_ne, Real.cos_two_pi, hk0]
    simp
  · rfl

private lemma two_mul_sum_choose_add_mid {r : ℕ} (hr : 1 ≤ r) :
    2 * (1 + ∑ j ∈ Finset.Ico 1 r, (2 * r).choose j) + (2 * r).choose r = 2 ^ (2 * r) := by
  have hsum := Nat.sum_range_choose (2 * r)
  rw [Finset.sum_range_succ, Nat.choose_self, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * r), Nat.choose_zero_right,
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ r) (by omega : r ≤ 2 * r),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : r < 2 * r)] at hsum
  have hsym : ∑ j ∈ Finset.Ico (r + 1) (2 * r), (2 * r).choose j =
      ∑ j ∈ Finset.Ico 1 r, (2 * r).choose j := by
    refine Finset.sum_bij (fun j _ ↦ 2 * r - j) (fun j hj ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_Ico.mp ha with ⟨_, ha2⟩
      rcases Finset.mem_Ico.mp hb with ⟨_, hb2⟩
      omega
    · rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
      exact ⟨2 * r - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rcases Finset.mem_Ico.mp hj with ⟨_, hj2⟩
      exact (Nat.choose_symm (by omega : j ≤ 2 * r)).symm
  rw [hsym] at hsum
  omega

theorem two_dvd_choose_two_mul {r : ℕ} (hr : 1 ≤ r) : 2 ∣ (2 * r).choose r := by
  have h := two_mul_sum_choose_add_mid hr
  have hpow : 2 ^ (2 * r) = 2 * 2 ^ (2 * r - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * r ≠ 0)
    rw [hm, Nat.succ_sub_one, pow_succ']
  rw [hpow] at h
  exact ⟨2 ^ (2 * r - 1) - (1 + ∑ j ∈ Finset.Ico 1 r, (2 * r).choose j), by omega⟩

theorem card_twoPartitions_two_mul {V : Type*} {S : Finset V} {r : ℕ}
    (hr : 1 ≤ r) (hS : #S = 2 * r) :
    #(twoPartitions S) =
      (∑ j ∈ Finset.Ico 1 r, (2 * r).choose j) + (2 * r).choose r / 2 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [card_twoPartitions S hne, hS]
  have h := two_mul_sum_choose_add_mid hr
  have hpow : 2 ^ (2 * r) = 2 * 2 ^ (2 * r - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * r ≠ 0)
    rw [hm, Nat.succ_sub_one, pow_succ']
  rw [hpow] at h
  omega

theorem unifiedCharpoly_of_assocGraph_iso {V E W : Type*} [Fintype W] [DecidableEq W]
    {H : MultiHypergraph V E} (hH : IsSimple H) {G : SimpleGraph W} [DecidableRel G.Adj]
    {t₁ t₂ : ℕ}
    (e : assocGraph H ≃g
      G ⊕g graphCopies t₁ (SimpleGraph.pathGraph 2) ⊕g
        graphCopies t₂ (SimpleGraph.pathGraph 3))
    (R : Type*) [CommRing R] :
    unifiedCharpoly R H =
      (G.adjMatrix R).charpoly * (Polynomial.X ^ 2 - 1) ^ t₁ *
        (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ t₂ := by
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq _
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  have h1 := charpoly_assocGraph_eq_unifiedCharpoly R hH
  rw [unifiedCharpoly_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
    at h1 ⊢
  rw [← h1, e.charpoly_adjMatrix_eq R]
  erw [SimpleGraph.charpoly_adjMatrix_sum, SimpleGraph.charpoly_adjMatrix_sum]
  rw [charpoly_adjMatrix_graphCopies, charpoly_adjMatrix_graphCopies,
    SimpleGraph.charpoly_adjMatrix_pathGraph_two, charpoly_adjMatrix_pathGraph_three]

theorem unifiedSpectrum_of_assocGraph_iso {V E W : Type*} [Fintype W] [DecidableEq W]
    {H : MultiHypergraph V E} (hH : IsSimple H) {G : SimpleGraph W} [DecidableRel G.Adj]
    {t₁ t₂ : ℕ}
    (e : assocGraph H ≃g
      G ⊕g graphCopies t₁ (SimpleGraph.pathGraph 2) ⊕g
        graphCopies t₂ (SimpleGraph.pathGraph 3)) :
    unifiedSpectrum H =
      (G.adjMatrix ℝ).charpoly.roots +
        Multiset.replicate t₁ 1 + Multiset.replicate t₁ (-1) +
        Multiset.replicate t₂ 0 + Multiset.replicate t₂ (Real.sqrt 2) +
        Multiset.replicate t₂ (-Real.sqrt 2) := by
  rw [← roots_unifiedCharpoly_eq_unifiedSpectrum, unifiedCharpoly_of_assocGraph_iso hH e ℝ]
  have hpG : ((G.adjMatrix ℝ).charpoly : ℝ[X]) ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hp2 : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ t₁) ≠ 0 := by
    rw [← SimpleGraph.charpoly_adjMatrix_pathGraph_two ℝ]
    exact ((Matrix.charpoly_monic _).pow t₁).ne_zero
  have hp3 : ((Polynomial.X ^ 3 - 2 * Polynomial.X : ℝ[X]) ^ t₂) ≠ 0 := by
    rw [← charpoly_adjMatrix_pathGraph_three ℝ]
    exact ((Matrix.charpoly_monic _).pow t₂).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hpG hp2) hp3),
    Polynomial.roots_mul (mul_ne_zero hpG hp2),
    roots_charpoly_pathGraph_two_pow, roots_charpoly_pathGraph_three_pow]
  simp only [add_assoc]

theorem count_unifiedSpectrum_of_assocGraph_iso {V E W : Type*} [Fintype W] [DecidableEq W]
    {H : MultiHypergraph V E} (hH : IsSimple H) {G : SimpleGraph W} [DecidableRel G.Adj]
    {t₁ t₂ : ℕ}
    (e : assocGraph H ≃g
      G ⊕g graphCopies t₁ (SimpleGraph.pathGraph 2) ⊕g
        graphCopies t₂ (SimpleGraph.pathGraph 3))
    (θ : ℝ) :
    (unifiedSpectrum H).count θ =
      (G.adjMatrix ℝ).charpoly.roots.count θ +
        (if θ = 1 ∨ θ = -1 then t₁ else 0) +
        (if θ = 0 ∨ θ = Real.sqrt 2 ∨ θ = -Real.sqrt 2 then t₂ else 0) := by
  rw [unifiedSpectrum_of_assocGraph_iso hH e]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hK2 : (Multiset.replicate t₁ (1 : ℝ)).count θ +
      (Multiset.replicate t₁ (-1 : ℝ)).count θ = if θ = 1 ∨ θ = -1 then t₁ else 0 := by
    simp only [Multiset.count_replicate]
    by_cases h1 : θ = 1
    · subst h1; simp [show (-1 : ℝ) ≠ 1 by norm_num]
    · by_cases hm1 : θ = -1
      · subst hm1; simp [show (1 : ℝ) ≠ -1 by norm_num]
      · simp [Ne.symm h1, Ne.symm hm1, h1, hm1]
  have hP3 : (Multiset.replicate t₂ (0 : ℝ)).count θ +
      (Multiset.replicate t₂ (Real.sqrt 2)).count θ +
      (Multiset.replicate t₂ (-Real.sqrt 2)).count θ =
      if θ = 0 ∨ θ = Real.sqrt 2 ∨ θ = -Real.sqrt 2 then t₂ else 0 := by
    simp only [Multiset.count_replicate]
    by_cases h0 : θ = 0
    · subst h0; simp [hpos.ne', neg_ne_zero.mpr hpos.ne']
    · by_cases hs : θ = Real.sqrt 2
      · subst hs
        have hne : -Real.sqrt 2 ≠ Real.sqrt 2 := by linarith
        simp [hpos.ne'.symm, hne]
      · by_cases hms : θ = -Real.sqrt 2
        · subst hms
          have hne : Real.sqrt 2 ≠ -Real.sqrt 2 := by linarith
          simp [(neg_ne_zero.mpr hpos.ne').symm, hne]
        · simp [Ne.symm h0, Ne.symm hs, Ne.symm hms, h0, hs, hms]
  simp only [Multiset.count_add]
  omega

lemma properNonemptySubsets_sdiff [DecidableEq V] {S A : Finset V}
    (hsub : A ⊆ S) (hne : A.Nonempty) (hneq : A ≠ S) :
    S \ A ∈ properNonemptySubsets S := by
  rw [mem_properNonemptySubsets_iff]
  refine ⟨Finset.sdiff_nonempty.mpr fun hs ↦ hneq (Finset.Subset.antisymm hsub hs),
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ by
      obtain ⟨x, hx⟩ := hne
      exact (Finset.mem_sdiff.mp (h ▸ hsub hx)).2 hx⟩⟩

lemma disjoint_sdiff_union_compl [DecidableEq V] {S₁ S₂ B₁ B₂ : Finset V}
    (hd : Disjoint S₁ S₂) (h1 : B₁ ⊆ S₁) (h2 : B₂ ⊆ S₂) :
    (S₁ ∪ S₂) \ (B₁ ∪ B₂) = (S₁ \ B₁) ∪ (S₂ \ B₂) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨(hv1 | hv2), hnot⟩
    · left; exact ⟨hv1, fun h ↦ hnot (Or.inl h)⟩
    · right; exact ⟨hv2, fun h ↦ hnot (Or.inr h)⟩
  · rintro (⟨hv1, hn1⟩ | ⟨hv2, hn2⟩)
    · exact ⟨Or.inl hv1, fun h ↦ h.elim hn1 fun hb2 ↦
        Finset.disjoint_left.mp hd hv1 (h2 hb2)⟩
    · exact ⟨Or.inr hv2, fun h ↦ h.elim (fun hb1 ↦
        Finset.disjoint_left.mp hd (h1 hb1) hv2) hn2⟩

lemma sdiff_union_sdiff_left [DecidableEq V] {S₁ S₂ T : Finset V}
    (hd : Disjoint S₁ S₂) (hT : T ⊆ S₁) : S₁ \ ((S₁ \ T) ∪ S₂) = T := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
  refine ⟨fun ⟨hx, hnot⟩ ↦ by_contra fun hxn ↦ hnot (Or.inl ⟨hx, hxn⟩),
    fun hx ↦ ⟨hT hx, fun h ↦ h.elim (fun h1 ↦ h1.2 hx) fun h2 ↦
      Finset.disjoint_left.mp hd (hT hx) h2⟩⟩

lemma sdiff_union_sdiff_right [DecidableEq V] {S₁ S₂ T : Finset V}
    (hd : Disjoint S₁ S₂) (hT : T ⊆ S₂) : S₂ \ (S₁ ∪ (S₂ \ T)) = T := by
  rw [Finset.union_comm]; exact sdiff_union_sdiff_left hd.symm hT

lemma union_sdiff_subset_left [DecidableEq V] {S₁ S₂ T : Finset V}
    (hd : Disjoint S₁ S₂) (hT : T ⊆ S₁) : (S₁ ∪ S₂) \ T = (S₁ \ T) ∪ S₂ := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
  refine ⟨fun ⟨hx, hn⟩ ↦ hx.elim (fun h1 ↦ Or.inl ⟨h1, hn⟩) fun h2 ↦ Or.inr h2,
    fun h ↦ h.elim (fun ⟨h1, hn⟩ ↦ ⟨Or.inl h1, hn⟩) fun h2 ↦
      ⟨Or.inr h2, fun hx ↦ Finset.disjoint_left.mp hd (hT hx) h2⟩⟩

lemma union_sdiff_subset_right [DecidableEq V] {S₁ S₂ T : Finset V}
    (hd : Disjoint S₁ S₂) (hT : T ⊆ S₂) : (S₁ ∪ S₂) \ T = S₁ ∪ (S₂ \ T) := by
  rw [Finset.union_comm, union_sdiff_subset_left hd.symm hT, Finset.union_comm]

lemma mixedComplPairs_pair_eq [DecidableEq V] {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    {Q : Finset (Finset V)} (hQ : Q ∈ mixedComplPairs S₁ S₂) {X : Finset V} (hX : X ∈ Q) :
    Q = {X, (S₁ ∪ S₂) \ X} := by
  rw [mem_mixedComplPairs_iff] at hQ
  rcases hQ with ⟨A₁, hA₁, A₂, hA₂, rfl⟩
  rcases mem_properNonemptySubsets_iff.mp hA₁ with ⟨_, hA₁sub⟩
  rcases mem_properNonemptySubsets_iff.mp hA₂ with ⟨_, hA₂sub⟩
  have hcomp := disjoint_sdiff_union_compl hdisj hA₁sub.subset hA₂sub.subset
  simp only [Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl
  · rw [hcomp]
  · rw [disjoint_sdiff_union_compl hdisj Finset.sdiff_subset Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hA₁sub.subset, Finset.sdiff_sdiff_eq_self hA₂sub.subset,
      Finset.pair_comm]

private lemma mixedComplRep_exists {S₁ S₂ : Finset V} (h1 : S₁.Nonempty)
    {Q : Finset (Finset V)} (hQ : Q ∈ mixedComplPairs S₁ S₂) :
    ∃ X ∈ Q, Classical.choose h1 ∈ X := by
  classical
  rw [mem_mixedComplPairs_iff] at hQ
  rcases hQ with ⟨A₁, _, A₂, _, rfl⟩
  by_cases h : Classical.choose h1 ∈ A₁
  · exact ⟨A₁ ∪ A₂, Finset.mem_insert_self _ _, Finset.mem_union_left _ h⟩
  · exact ⟨(S₁ \ A₁) ∪ (S₂ \ A₂), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Classical.choose_spec h1, h⟩)⟩

/-- Canonical representative parts (`b = 0` or `b = 1`) of a mixed complementary $2$-partition
`Q ∈ mixedComplPairs S₁ S₂`. -/
noncomputable def mixedComplRep {S₁ S₂ : Finset V} (h1 : S₁.Nonempty)
    (Q : {Q : Finset (Finset V) // Q ∈ mixedComplPairs S₁ S₂}) (b : Fin 2) : Finset V :=
  let _ := Classical.decEq V
  let X := Classical.choose (mixedComplRep_exists h1 Q.2)
  if b = 0 then X else (S₁ ∪ S₂) \ X

lemma mixedComplRep_one [DecidableEq V] {S₁ S₂ : Finset V} (h1 : S₁.Nonempty)
    (Q : {Q : Finset (Finset V) // Q ∈ mixedComplPairs S₁ S₂}) :
    mixedComplRep h1 Q 1 = (S₁ ∪ S₂) \ mixedComplRep h1 Q 0 := by
  dsimp [mixedComplRep]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]

lemma mixedComplRep_props [DecidableEq V] {S₁ S₂ : Finset V}
    (h1 : S₁.Nonempty) (hdisj : Disjoint S₁ S₂)
    (Q : {Q : Finset (Finset V) // Q ∈ mixedComplPairs S₁ S₂}) :
    let X := mixedComplRep h1 Q 0
    let Y := mixedComplRep h1 Q 1
    X ∈ Q.1 ∧ Y ∈ Q.1 ∧ Disjoint X Y ∧ X ∪ Y = S₁ ∪ S₂ ∧
      (X ∩ S₁).Nonempty ∧ (X ∩ S₁) ⊂ S₁ ∧
      (X ∩ S₂).Nonempty ∧ (X ∩ S₂) ⊂ S₂ ∧
      (Y ∩ S₁).Nonempty ∧ (Y ∩ S₁) ⊂ S₁ ∧
      (Y ∩ S₂).Nonempty ∧ (Y ∩ S₂) ⊂ S₂ ∧
      Classical.choose h1 ∈ X ∧ Classical.choose h1 ∉ Y := by
  have hXspec := Classical.choose_spec (mixedComplRep_exists h1 Q.2)
  generalize hXeq : Classical.choose (mixedComplRep_exists h1 Q.2) = X at hXspec
  have h0eq : mixedComplRep h1 Q 0 = X := by simp [mixedComplRep, hXeq]
  have hQ := Q.2
  rw [mem_mixedComplPairs_iff] at hQ
  rcases hQ with ⟨A₁, hA₁, A₂, hA₂, hQeq⟩
  rcases mem_properNonemptySubsets_iff.mp hA₁ with ⟨hA₁ne, hA₁sub⟩
  rcases mem_properNonemptySubsets_iff.mp hA₂ with ⟨hA₂ne, hA₂sub⟩
  have hB₁p := properNonemptySubsets_sdiff hA₁sub.subset hA₁ne hA₁sub.ne
  have hB₂p := properNonemptySubsets_sdiff hA₂sub.subset hA₂ne hA₂sub.ne
  rcases mem_properNonemptySubsets_iff.mp hB₁p with ⟨hB₁ne, hB₁sub⟩
  rcases mem_properNonemptySubsets_iff.mp hB₂p with ⟨hB₂ne, hB₂sub⟩
  have hinter : ∀ {B₁ B₂ : Finset V}, B₁ ⊆ S₁ → B₂ ⊆ S₂ →
      (B₁ ∪ B₂) ∩ S₁ = B₁ ∧ (B₁ ∪ B₂) ∩ S₂ = B₂ := by
    intro B₁ B₂ hb1 hb2
    constructor <;> ext v <;> simp only [Finset.mem_inter, Finset.mem_union]
    · exact ⟨fun ⟨hv, hv1⟩ ↦ hv.elim id fun hv2 ↦
        (Finset.disjoint_left.mp hdisj hv1 (hb2 hv2)).elim, fun hv ↦ ⟨Or.inl hv, hb1 hv⟩⟩
    · exact ⟨fun ⟨hv, hv2⟩ ↦ hv.elim (fun hv1 ↦
        (Finset.disjoint_left.mp hdisj (hb1 hv1) hv2).elim) id, fun hv ↦ ⟨Or.inr hv, hb2 hv⟩⟩
  have hXmem : X ∈ ({A₁ ∪ A₂, (S₁ \ A₁) ∪ (S₂ \ A₂)} : Finset (Finset V)) := hQeq ▸ hXspec.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hXmem
  dsimp only
  rw [mixedComplRep_one h1 Q, h0eq]
  rcases hXmem with rfl | rfl
  · have hY := disjoint_sdiff_union_compl hdisj hA₁sub.subset hA₂sub.subset
    have hiX := hinter hA₁sub.subset hA₂sub.subset
    have hiY := hinter hB₁sub.subset hB₂sub.subset
    rw [hY, hiX.1, hiX.2, hiY.1, hiY.2]
    refine ⟨hXspec.1, hQeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_,
      hA₁ne, hA₁sub, hA₂ne, hA₂sub, hB₁ne, hB₁sub, hB₂ne, hB₂sub, hXspec.2, fun hm ↦ ?_⟩
    · rw [← hY]; exact disjoint_sdiff_self_right
    · rw [← hY, Finset.union_sdiff_of_subset (Finset.union_subset_union hA₁sub.subset
        hA₂sub.subset)]
    · rw [← hY] at hm; exact (Finset.mem_sdiff.mp hm).2 hXspec.2
  · have hY : (S₁ ∪ S₂) \ ((S₁ \ A₁) ∪ (S₂ \ A₂)) = A₁ ∪ A₂ := by
      rw [disjoint_sdiff_union_compl hdisj hB₁sub.subset hB₂sub.subset,
        Finset.sdiff_sdiff_eq_self hA₁sub.subset, Finset.sdiff_sdiff_eq_self hA₂sub.subset]
    have hiX := hinter hB₁sub.subset hB₂sub.subset
    have hiY := hinter hA₁sub.subset hA₂sub.subset
    rw [hY, hiX.1, hiX.2, hiY.1, hiY.2]
    refine ⟨hXspec.1, hQeq ▸ Finset.mem_insert_self _ _, ?_, ?_,
      hB₁ne, hB₁sub, hB₂ne, hB₂sub, hA₁ne, hA₁sub, hA₂ne, hA₂sub, hXspec.2, fun hm ↦ ?_⟩
    · rw [← hY]; exact disjoint_sdiff_self_right
    · rw [← hY, Finset.union_sdiff_of_subset (Finset.union_subset_union hB₁sub.subset
        hB₂sub.subset)]
    · rw [← hY] at hm; exact (Finset.mem_sdiff.mp hm).2 hXspec.2

end SharedHelpers

end Papers.arxiv_2411_07214

