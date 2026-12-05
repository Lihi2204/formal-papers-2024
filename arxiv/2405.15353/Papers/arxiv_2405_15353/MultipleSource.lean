module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2405_15353.SourceCascade

import Papers.arxiv_2405_15353.MultipleTarget

/-!
# The Multiple Source Approach

Edge-step contraction, main multiple-source upper bound, single-source and finite-star
specializations, and finite-subgraph reduction for infinite connected graphs, formalizing
Lemma 3.4 through Corollary 3.7 of Section 3 (`\label{sec:second}`, `lines 531–634`) of
J. P. Gollin, K. Hendrey, H. Huang, T. Huynh, B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu,
*Sharing tea on a graph* (`arXiv:2405.15353v2`).

All declarations live in `namespace Papers.arxiv_2405_15353`.

## Main declarations

- `sortedOtherEnum`, `cutoffIndex`, `sortedOtherEnum_block_spec`: lexicographically sorted
  enumerations of $V(G) \setminus \{v\}$ isolating a constant-weight subset as a contiguous block.
- `phiMax_le_of_isEdgeSharingStep`: contraction $\phi_{w'}(w'(v)) \le \phi_w(w(v))$ under a
  single edge-sharing move.
- `maxWeight_le_phiMax`, `phiMax_eq_pathTargetFun_of_sorted_pos`: main multiple-source upper bound
  $w^*(v) \le \phi_w(w(v)) = f_{(x_1, \dots, x_k); w}(w(v))$.
- `maxWeight_unitWeight_eq_of_finite`: exact single-source value
  $w^*(v) = \frac{1}{d_G(r, v) + 1}$ on finite connected graphs.
- `weight_le_one_div_dist_add_one_of_isEdgeShareReachable_via_finite`: second proof of
  `\label{thm:main}` for arbitrary (possibly infinite) connected graphs (`lines 606–617`).
- `maxWeight_starGraph_eq_phiMax`, `maxWeight_starGraph_eq_pathTargetFun`: tightness on finite
  star graphs $K_{1, t}$.

## Source correspondence

- `arXivVersion2.tex`, §3 (`\label{sec:second}`, `lines 531–634`):
  - `\label{lem:key-proof2}` (`lines 531–575`): `phiMax_le_of_isEdgeSharingStep`.
  - `\label{prop:main2}` (`lines 580–588`): `maxWeight_le_phiMax`,
    `phiMax_eq_pathTargetFun_of_sorted_pos`.
  - `\label{cor-singlesourcesink}` (`lines 590–602`): `maxWeight_unitWeight_eq_of_finite`.
  - Second proof of `\label{thm:main}` (`lines 606–617`):
    `weight_le_one_div_dist_add_one_of_isEdgeShareReachable_via_finite`.
  - `\label{cor-finitestars}` (`lines 621–633`): `maxWeight_starGraph_eq_phiMax`,
    `maxWeight_starGraph_eq_pathTargetFun`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2405_15353

open SimpleGraph

/-! ### 3. Edge-Step Contraction and Main Multiple-Source Upper Bound -/

section MultipleSourceBound

variable {V : Type*}

/-- Auxiliary sorted list of vertices in `OtherVerts V v`. -/
noncomputable def sortedOtherList [Fintype V] (v : V) (w w' : V → ℝ≥0)
    (S : Finset (OtherVerts V v)) : List (OtherVerts V v) :=
  let _ := Classical.propDecidable
  let _ : Fintype (OtherVerts V v) := Subtype.fintype _
  let key : OtherVerts V v → ℝ≥0 ×ₗ ℕ ×ₗ ℝ≥0 := fun u ↦
    toLex (w' u.1, toLex (if u ∈ S then (0 : ℕ) else 1, w u.1))
  (Finset.univ.toList).mergeSort (fun a b ↦ decide (key a ≤ key b))

lemma sortedOtherList_length [Fintype V] (v : V) (w w' : V → ℝ≥0)
    (S : Finset (OtherVerts V v)) :
    (sortedOtherList v w w' S).length = Fintype.card V - 1 := by
  dsimp only [sortedOtherList]
  let _ := Classical.propDecidable
  let _ : Fintype (OtherVerts V v) := Subtype.fintype _
  rw [(List.mergeSort_perm _ _).length_eq, Finset.length_toList,
    Finset.card_univ, card_otherVerts v]

lemma sortedOtherList_nodup [Fintype V] (v : V) (w w' : V → ℝ≥0)
    (S : Finset (OtherVerts V v)) :
    (sortedOtherList v w w' S).Nodup := by
  dsimp only [sortedOtherList]
  let _ := Classical.propDecidable
  let _ : Fintype (OtherVerts V v) := Subtype.fintype _
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

private lemma mem_sortedOtherList [Fintype V] (v : V) (w w' : V → ℝ≥0)
    (S : Finset (OtherVerts V v)) (u : OtherVerts V v) :
    u ∈ sortedOtherList v w w' S := by
  dsimp only [sortedOtherList]
  let _ := Classical.propDecidable
  let _ : Fintype (OtherVerts V v) := Subtype.fintype _
  exact (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ u))

/-- Construct an enumeration `σ : Fin (Fintype.card V - 1) ≃ OtherVerts V v` sorted
lexicographically by `(w' u.1, if u ∈ S then 0 else 1, w u.1)`. -/
noncomputable def sortedOtherEnum [Fintype V] (v : V) (w w' : V → ℝ≥0)
    (S : Finset (OtherVerts V v)) :
    Fin (Fintype.card V - 1) ≃ OtherVerts V v := by
  exact Equiv.ofBijective
    (fun i : Fin (Fintype.card V - 1) ↦
      (sortedOtherList v w w' S)[i.1]'((sortedOtherList_length v w w' S).symm ▸ i.isLt))
    ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff (sortedOtherList_nodup v w w' S)).mp hij),
     fun u ↦ by
       obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (mem_sortedOtherList v w w' S u)
       exact ⟨⟨idx, sortedOtherList_length v w w' S ▸ hidx⟩, rfl⟩⟩

lemma sortedOtherEnum_mono [Fintype V] (v : V) (w w' : V → ℝ≥0)
    (S : Finset (OtherVerts V v)) :
    let _ := Classical.propDecidable
    Monotone (fun j ↦
      toLex (w' (sortedOtherEnum v w w' S j).1,
        toLex (if sortedOtherEnum v w w' S j ∈ S then (0 : ℕ) else 1,
          w (sortedOtherEnum v w w' S j).1))) := by
  intro instDec i j hij
  let _ : DecidablePred (· ∈ S) := fun u ↦ instDec (u ∈ S)
  let instF : Fintype (OtherVerts V v) := Subtype.fintype _
  let key : OtherVerts V v → ℝ≥0 ×ₗ ℕ ×ₗ ℝ≥0 := fun u ↦
    toLex (w' u.1, toLex (if u ∈ S then (0 : ℕ) else 1, w u.1))
  let r : OtherVerts V v → OtherVerts V v → Bool := fun a b ↦ decide (key a ≤ key b)
  have hlen := sortedOtherList_length v w w' S
  have hpair : (sortedOtherList v w w' S).Pairwise (fun a b ↦ r a b = true) := by
    dsimp only [sortedOtherList]
    exact List.pairwise_mergeSort
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rcases le_total (key a) (key b) with h | h
        · simp [h]
        · simp [h])
      (@Finset.univ (OtherVerts V v) instF).toList
  have hget : ∀ k : Fin (Fintype.card V - 1),
      sortedOtherEnum v w w' S k = (sortedOtherList v w w' S)[k.1]'(hlen.symm ▸ k.isLt) :=
    fun _ ↦ rfl
  dsimp only
  rw [hget i, hget j]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hrel := List.Pairwise.rel_get_of_lt hpair
      (a := ⟨i.1, hlen.symm ▸ i.isLt⟩) (b := ⟨j.1, hlen.symm ▸ j.isLt⟩) hlt
    simp only [List.get_eq_getElem, r] at hrel
    exact of_decide_eq_true hrel

lemma sortedOtherEnum_monotone_w' [Fintype V] (v : V) (w w' : V → ℝ≥0)
    (S : Finset (OtherVerts V v)) :
    Monotone (fun j ↦ w' (sortedOtherEnum v w w' S j).1) := by
  classical
  intro i j hij
  have h := sortedOtherEnum_mono v w w' S hij
  rcases Prod.Lex.le_iff.mp h with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

/-- Cutoff index `ℓ(w', a)` counting vertices in `OtherVerts V v` with `w' x < a`. -/
noncomputable def cutoffIndex [Fintype V] (v : V) (w' : V → ℝ≥0) (a : ℝ) :
    Fin ((Fintype.card V - 1) + 1) := by
  classical
  let _ : Fintype (OtherVerts V v) := Subtype.fintype _
  refine ⟨(Finset.univ.filter fun u : OtherVerts V v ↦ (w' u.1 : ℝ) < a).card, ?_⟩
  have hle : (Finset.univ.filter fun u : OtherVerts V v ↦ (w' u.1 : ℝ) < a).card ≤
      Fintype.card (OtherVerts V v) := Finset.card_filter_le _ _
  rw [card_otherVerts v] at hle
  exact Nat.lt_succ_of_le hle

private lemma card_fin_filter_lt {m : ℕ} (j : Fin m) :
    (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)).card = j.1 := by
  refine (Finset.card_bij
    (fun (k : Fin m) (hk : k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)) ↦
      (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin j.1))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun idx _ ↦ ⟨⟨idx.1, lt_trans idx.2 j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩,
      Fin.ext rfl⟩)).trans (Fintype.card_fin j.1)

private lemma add_one_le_card_filter_of_antitone {m : ℕ} {P : Fin m → Prop} [DecidablePred P]
    (hanti : ∀ j : Fin m, P j → ∀ k : Fin m, k.1 ≤ j.1 → P k) {j : Fin m} (hj : P j) :
    j.1 + 1 ≤ (Finset.univ.filter P).card := by
  classical
  have hsub : insert j (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)) ⊆
      Finset.univ.filter P := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hlt
    · exact hj
    · exact hanti j hj k hlt.le
  have hnotMem : j ∉ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1) := by simp
  have hcard_ins : (insert j (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1))).card = j.1 + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem, card_fin_filter_lt j]
  exact hcard_ins ▸ Finset.card_le_card hsub

lemma cutoffIndex_spec_of_monotone [Fintype V] (v : V) (w' : V → ℝ≥0) (a : ℝ)
    (σ : Fin (Fintype.card V - 1) ≃ OtherVerts V v)
    (hmono : Monotone (fun j ↦ w' (σ j).1)) :
    (∀ j : Fin (Fintype.card V - 1),
      j.1 < (cutoffIndex v w' a).1 → (w' (σ j).1 : ℝ) < a) ∧
    (∀ j : Fin (Fintype.card V - 1),
      (cutoffIndex v w' a).1 ≤ j.1 → a ≤ (w' (σ j).1 : ℝ)) := by
  classical
  let m := Fintype.card V - 1
  let P : Fin m → Prop := fun j ↦ (w' (σ j).1 : ℝ) < a
  have hcard : (cutoffIndex v w' a).1 = (Finset.univ.filter P).card := by
    simp only [cutoffIndex]
    refine Finset.card_bij (fun u _ ↦ σ.symm u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hu ⊢
      simpa using hu
    · intro u₁ _ u₂ _ h
      exact σ.symm.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hj
      refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
  have hsub_or : ∀ j : Fin m, P j → ∀ k : Fin m, k.1 ≤ j.1 → P k := by
    intro j hj k hkj
    have hle : (w' (σ k).1 : ℝ) ≤ (w' (σ j).1 : ℝ) := by exact_mod_cast hmono hkj
    exact lt_of_le_of_lt hle hj
  constructor
  · intro j hj
    rw [hcard] at hj
    by_contra hnot
    have hsub : Finset.univ.filter P ⊆ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      push Not at hge
      exact hnot (hsub_or k hk j hge)
    have hle_card : (Finset.univ.filter P).card ≤
        (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)).card := Finset.card_le_card hsub
    have hlt_card : (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)).card ≤ j.1 :=
      (card_fin_filter_lt j).le
    omega
  · intro j hj
    rw [hcard] at hj
    by_contra hnot
    push Not at hnot
    have hle_card := add_one_le_card_filter_of_antitone hsub_or hnot
    omega

/-- Contiguous block characterization for a subset `S : Finset (OtherVerts V v)` on which `w'`
takes a constant value `c`: in `sortedOtherEnum v w w' S`, the elements of `S` occupy
`[s, s + S.card - 1]` in non-decreasing order of `w`, where `s` is the number of `u` with
`w' u.1 < c`. -/
lemma sortedOtherEnum_block_spec [Fintype V] (v : V) (w w' : V → ℝ≥0)
    (S : Finset (OtherVerts V v)) (c : ℝ≥0) (hS : ∀ u ∈ S, w' u.1 = c) :
    ∃ hlen : (cutoffIndex v w' (c : ℝ)).1 + S.card ≤ Fintype.card V - 1,
      let σ := sortedOtherEnum v w w' S
      let s := (cutoffIndex v w' (c : ℝ)).1
      (∀ k : Fin S.card,
        σ ⟨s + k.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.2 s) hlen⟩ ∈ S) ∧
      (∀ j : Fin (Fintype.card V - 1),
        σ j ∈ S ↔ s ≤ j.1 ∧ j.1 < s + S.card) ∧
      (∀ k₁ k₂ : Fin S.card, k₁ ≤ k₂ →
        w (σ ⟨s + k₁.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k₁.2 s) hlen⟩).1 ≤
          w (σ ⟨s + k₂.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k₂.2 s) hlen⟩).1) := by
  classical
  dsimp only
  set m := Fintype.card V - 1
  let σ : Fin m ≃ OtherVerts V v := sortedOtherEnum v w w' S
  set s := (cutoffIndex v w' (c : ℝ)).1
  have hmono' := sortedOtherEnum_monotone_w' v w w' S
  have ⟨hleft, hright⟩ := cutoffIndex_spec_of_monotone v w' (c : ℝ) σ hmono'
  let S_idx : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ σ j ∈ S
  have hS_idx_card : S_idx.card = S.card := by
    refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
    · intro j hj
      simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj
    · intro j₁ _ j₂ _ h
      exact σ.injective h
    · intro u huS
      refine ⟨σ.symm u, ?_, σ.apply_symm_apply u⟩
      simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, σ.apply_symm_apply]
      exact huS
  have hmem_iff : ∀ j : Fin m, σ j ∈ S ↔
      s ≤ j.1 ∧ ∀ k : Fin m, s ≤ k.1 → σ k ∉ S → j.1 < k.1 := by
    intro j
    constructor
    · intro hjS
      have hw'j : (w' (σ j).1 : ℝ) = (c : ℝ) := by exact_mod_cast hS (σ j) hjS
      have hs_le : s ≤ j.1 := by
        by_contra hlt
        push Not at hlt
        linarith [hleft j hlt]
      refine ⟨hs_le, fun k hsk hkS ↦ ?_⟩
      by_contra hkj
      push Not at hkj
      have hlex := sortedOtherEnum_mono v w w' S hkj
      have hjS' : sortedOtherEnum v w w' S j ∈ S := hjS
      have hkS' : sortedOtherEnum v w w' S k ∉ S := hkS
      rcases Prod.Lex.le_iff.mp hlex with h1 | ⟨h1, h2⟩
      · dsimp only at h1
        have hw'k : (c : ℝ) ≤ (w' (σ k).1 : ℝ) := hright k hsk
        have hw'k' : c ≤ w' (σ k).1 := by exact_mod_cast hw'k
        rw [hS (σ j) hjS] at h1
        exact (not_lt_of_ge hw'k') h1
      · rcases Prod.Lex.le_iff.mp h2 with h2a | ⟨h2a, _⟩
        · simp [hjS', hkS'] at h2a
        · simp [hjS', hkS'] at h2a
    · rintro ⟨hsj, hbefore⟩
      by_contra hjS
      exact (lt_irrefl j.1) (hbefore j hsj hjS)
  have hcard_lt : s + S.card ≤ m := by
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin m ↦ r.1 < s) S_idx := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      have hw'r : (w' (σ r).1 : ℝ) < (c : ℝ) := hleft r hr1
      have : (w' (σ r).1 : ℝ) = (c : ℝ) := by exact_mod_cast hS (σ r) hr2
      linarith
    have hcard1 : (Finset.univ.filter fun r : Fin m ↦ r.1 < s).card = s := by
      have hs_le_m : s ≤ m := Nat.le_of_lt_succ (cutoffIndex v w' (c : ℝ)).2
      refine (Finset.card_bij (fun r hr ↦
          (⟨r.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; exact hr⟩ : Fin s))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun idx _ ↦ ⟨⟨idx.1, by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact idx.2,
          Fin.ext rfl⟩)).trans ?_
      simp
    have hsum := Finset.card_union_of_disjoint hdisj
    have hle_univ := Finset.card_le_univ
      ((Finset.univ.filter fun r : Fin m ↦ r.1 < s) ∪ S_idx)
    rw [hsum, hcard1, hS_idx_card, Fintype.card_fin] at hle_univ
    exact hle_univ
  have hS_eq : S_idx = Finset.univ.filter fun j : Fin m ↦ s ≤ j.1 ∧ j.1 < s + S.card := by
    refine Finset.eq_of_subset_of_card_le (fun r hrS ↦ ?_) ?_
    · simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hrS ⊢
      have hs_le : s ≤ r.1 := ((hmem_iff r).mp hrS).1
      refine ⟨hs_le, ?_⟩
      by_contra hge
      push Not at hge
      have hsub_S : (Finset.univ.filter fun j : Fin m ↦ s ≤ j.1 ∧ j.1 ≤ r.1) ⊆ S_idx := by
        intro z hz
        simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact (hmem_iff z).mpr ⟨hz.1, fun k hsk hkS ↦
          lt_of_le_of_lt hz.2 (((hmem_iff r).mp hrS).2 k hsk hkS)⟩
      have hcard_img :
          (Finset.univ.filter fun j : Fin m ↦ s ≤ j.1 ∧ j.1 ≤ r.1).card =
          r.1 + 1 - s := by
        refine (Finset.card_bij (fun j hj ↦
            (⟨j.1 - s, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩ :
              Fin (r.1 + 1 - s)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            exact Fin.ext (by have := Fin.mk.inj h; omega))
          (fun idx _ ↦ ⟨⟨s + idx.1, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by simp)⟩)).trans ?_
        simp
      have := Finset.card_le_card hsub_S
      omega
    · have hcard_f : (Finset.univ.filter fun j : Fin m ↦ s ≤ j.1 ∧ j.1 < s + S.card).card =
          S.card := by
        refine (Finset.card_bij (fun j hj ↦
            (⟨j.1 - s, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩ :
              Fin S.card))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            exact Fin.ext (by have := Fin.mk.inj h; omega))
          (fun idx _ ↦ ⟨⟨s + idx.1, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by simp)⟩)).trans ?_
        simp
      omega
  have hmem_range : ∀ j : Fin m, σ j ∈ S ↔ s ≤ j.1 ∧ j.1 < s + S.card := by
    intro j
    have : j ∈ S_idx ↔ j ∈ Finset.univ.filter fun j : Fin m ↦ s ≤ j.1 ∧ j.1 < s + S.card := by
      rw [hS_eq]
    simpa [S_idx] using this
  refine ⟨hcard_lt,
    fun k ↦ (hmem_range _).mpr ⟨Nat.le_add_right s k.1, Nat.add_lt_add_left k.2 s⟩,
    hmem_range, ?_⟩
  intro k₁ k₂ hk
  have hlex := sortedOtherEnum_mono v w w' S (show (⟨s + k₁.1, by omega⟩ : Fin m) ≤
    ⟨s + k₂.1, by omega⟩ by simp [Fin.le_def, hk])
  have hk₁S : sortedOtherEnum v w w' S ⟨s + k₁.1, by omega⟩ ∈ S :=
    (hmem_range _).mpr ⟨Nat.le_add_right s k₁.1, Nat.add_lt_add_left k₁.2 s⟩
  have hk₂S : sortedOtherEnum v w w' S ⟨s + k₂.1, by omega⟩ ∈ S :=
    (hmem_range _).mpr ⟨Nat.le_add_right s k₂.1, Nat.add_lt_add_left k₂.2 s⟩
  rcases Prod.Lex.le_iff.mp hlex with h1 | ⟨_, h2⟩
  · dsimp only at h1
    rw [hS _ hk₁S, hS _ hk₂S] at h1
    exact (lt_irrefl _ h1).elim
  · rcases Prod.Lex.le_iff.mp h2 with h2a | ⟨_, h2b⟩
    · simp [hk₁S, hk₂S] at h2a
    · exact h2b

/-- Lemma 3.4: on a finite connected graph `G`, if `w'` is obtained
from `w` by a single edge-sharing move, then $\phi_{w'}(w'(v)) \le \phi_w(w(v))$. -/
theorem phiMax_le_of_isEdgeSharingStep [Fintype V] {G : SimpleGraph V}
    (v : V) {w w' : V → ℝ≥0} (hstep : IsEdgeSharingStep G w w') :
    phiMax G v w' (w' v) ≤ phiMax G v w (w v) := by
  classical
  rcases hstep with ⟨x, y, hadj, rfl⟩
  -- Ensure w x ≤ w y by symmetry of {x, y} and G.Adj
  wlog hle_xy : w x ≤ w y generalizing x y with hsymm
  · have hpair : ({x, y} : Set V) = {y, x} := Set.pair_comm x y
    rw [hpair]
    exact hsymm y x hadj.symm (le_of_not_ge hle_xy)
  have hxy : x ≠ y := hadj.ne
  set w' := shareOn ({x, y} : Set V) w
  set m := Fintype.card V - 1
  by_cases hv_mem : v ∈ ({x, y} : Set V)
  · -- Case 2: v ∈ {x, y}
    have hv_or : v = x ∨ v = y := by simpa using hv_mem
    obtain ⟨z, hzv, hvz_adj, hpair_vz⟩ :
        ∃ z : V, z ≠ v ∧ G.Adj v z ∧ ({x, y} : Set V) = {v, z} := by
      rcases hv_or with rfl | rfl
      · exact ⟨y, hxy.symm, hadj, rfl⟩
      · exact ⟨x, hxy, hadj.symm, Set.pair_comm x v⟩
    have hw'v : w' v = (w v + w z) / 2 := by
      simp only [w', hpair_vz]
      exact shareOn_pair_left hzv.symm w
    have hw'z : w' z = w' v := by
      rw [hw'v]
      simp only [w', hpair_vz]
      exact shareOn_pair_right hzv.symm w
    let z' : OtherVerts V v := ⟨z, hzv⟩
    let S : Finset (OtherVerts V v) := {z'}
    let σ := sortedOtherEnum v w w' S
    let ℓ := cutoffIndex v w' (w' v : ℝ)
    have hmono' := sortedOtherEnum_monotone_w' v w w' S
    have ⟨hleft, hright⟩ := cutoffIndex_spec_of_monotone v w' (w' v : ℝ) σ hmono'
    obtain ⟨hlen, hblock⟩ := sortedOtherEnum_block_spec v w w' S (w' v) fun u hu ↦ by
      simp only [S, Finset.mem_singleton] at hu; subst hu; exact hw'z
    have hℓ_lt : ℓ.1 < m := by
      simp only [S, Finset.card_singleton] at hlen; omega
    have hσℓ : σ ⟨ℓ.1, hℓ_lt⟩ = z' := by
      have hmem : σ ⟨ℓ.1, hℓ_lt⟩ ∈ S := by
        convert hblock.1 ⟨0, by simp [S]⟩ using 2
      simpa [S] using hmem
    have hw'_eq_w_after : ∀ j : Fin m, ℓ.1 + 1 ≤ j.1 → w' (σ j).1 = w (σ j).1 := by
      intro j hj
      have hne_z : (σ j).1 ≠ z := by
        intro h
        have hj_eq : σ j = z' := Subtype.ext h
        have hj_in : σ j ∈ S := by simp [S, hj_eq]
        have := (hblock.2.1 j).mp hj_in
        simp only [S, Finset.card_singleton] at this
        omega
      have hne_v : (σ j).1 ≠ v := (σ j).2
      simp only [w', hpair_vz]
      exact shareOn_pair_of_ne hne_v hne_z w
    have hdist_zv : G.dist z v = 1 := by
      rw [SimpleGraph.dist_comm]
      exact dist_eq_one_iff_adj.mpr hvz_adj
    have hf_step : pathTargetFun G v w' [z] (w' v : ℝ) =
        pathTargetFun G v w [z] (w v : ℝ) := by
      rw [pathTargetFun_singleton_eq, pathTargetFun_singleton_eq, hdist_zv, hw'z, hw'v]
      push_cast
      field_simp
      ring
    have hℓ_cast : (⟨ℓ.1, hℓ_lt⟩ : Fin m).castSucc = ℓ := Fin.ext rfl
    have hphi_after :
        phiAt G v w' σ (⟨ℓ.1, hℓ_lt⟩ : Fin m).succ (pathTargetFun G v w' [z] (w' v : ℝ)) =
        phiAt G v w σ (⟨ℓ.1, hℓ_lt⟩ : Fin m).succ (pathTargetFun G v w [z] (w v : ℝ)) := by
      rw [hf_step]
      simp only [phiAt_def, enumSuffix_def]
      generalize pathTargetFun G v w [z] (w v : ℝ) = b
      suffices h : ∀ (l : List (Fin m)), (∀ j ∈ l, ℓ.1 + 1 ≤ j.1) →
          pathTargetFun G v w' (l.map fun j ↦ (σ j).1) b =
            pathTargetFun G v w (l.map fun j ↦ (σ j).1) b from
        h _ fun j hj ↦ by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
          subst hget
          simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast, Fin.val_succ]
          omega
      intro l hl
      induction l generalizing b with
      | nil => rfl
      | cons j l ih =>
        rw [List.map_cons, pathTargetFun_cons, pathTargetFun_singleton,
          pathTargetFun_cons, pathTargetFun_singleton,
          hw'_eq_w_after j (hl j List.mem_cons_self)]
        exact ih _ fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
    calc
      phiMax G v w' (w' v : ℝ)
        = phiAt G v w' σ ℓ (w' v : ℝ) :=
          phiMax_eq_phiAt_of_monotone G v w' σ (w' v : ℝ) hmono' ℓ
            (fun j hj ↦ (hleft j hj).le) (fun j hj ↦ hright j hj)
      _ = phiAt G v w' σ (⟨ℓ.1, hℓ_lt⟩ : Fin m).castSucc (w' v : ℝ) := by rw [hℓ_cast]
      _ = phiAt G v w' σ (⟨ℓ.1, hℓ_lt⟩ : Fin m).succ (pathTargetFun G v w' [z] (w' v : ℝ)) := by
          rw [phiAt_castSucc, hσℓ]
      _ = phiAt G v w σ (⟨ℓ.1, hℓ_lt⟩ : Fin m).succ (pathTargetFun G v w [z] (w v : ℝ)) :=
          hphi_after
      _ = phiAt G v w σ ℓ (w v : ℝ) := by
          conv_rhs => rw [← hℓ_cast]
          rw [phiAt_castSucc, hσℓ]
      _ ≤ phiMax G v w (w v : ℝ) := phiAt_le_phiMax G v w σ ℓ (w v : ℝ)
  · -- Case 1: v ∉ {x, y}
    have hxv : x ≠ v := fun h ↦ hv_mem (by simp [h])
    have hyv : y ≠ v := fun h ↦ hv_mem (by simp [h])
    have hw'v : w' v = w v := shareOn_pair_of_ne hxv.symm hyv.symm w
    have hw'x : w' x = (w x + w y) / 2 := shareOn_pair_left hxy w
    have hw'y : w' y = (w x + w y) / 2 := shareOn_pair_right hxy w
    let x' : OtherVerts V v := ⟨x, hxv⟩
    let y' : OtherVerts V v := ⟨y, hyv⟩
    let S : Finset (OtherVerts V v) := {x', y'}
    have hx'y' : x' ≠ y' := fun h ↦ hxy (congr_arg Subtype.val h)
    have hScard : S.card = 2 := Finset.card_pair hx'y'
    let σ := sortedOtherEnum v w w' S
    let ℓ := cutoffIndex v w' (w' v : ℝ)
    have hmono' := sortedOtherEnum_monotone_w' v w w' S
    have ⟨hleft, hright⟩ := cutoffIndex_spec_of_monotone v w' (w' v : ℝ) σ hmono'
    obtain ⟨hlen, hblock⟩ := sortedOtherEnum_block_spec v w w' S ((w x + w y) / 2) fun u hu ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hw'x
      · exact hw'y
    set s := (cutoffIndex v w' (((w x + w y) / 2 : ℝ≥0) : ℝ)).1
    have hs_lt : s + 2 ≤ m := by omega
    have hσs_mem : σ ⟨s, by omega⟩ ∈ S := by
      have h0 := hblock.1 ⟨0, by omega⟩
      have hidx : (⟨s + 0, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) s) hlen⟩ : Fin m) =
          ⟨s, by omega⟩ := Fin.ext (by simp)
      rwa [hidx] at h0
    have hσs1_mem : σ ⟨s + 1, by omega⟩ ∈ S := by
      have h1 := hblock.1 ⟨1, by omega⟩
      have hidx : (⟨s + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) s) hlen⟩ : Fin m) =
          ⟨s + 1, by omega⟩ := Fin.ext rfl
      rwa [hidx] at h1
    have hσs_ne : σ ⟨s, by omega⟩ ≠ σ ⟨s + 1, by omega⟩ := fun h ↦ by
      have := Fin.mk.inj (σ.injective h); omega
    have hw_s_le : w (σ ⟨s, by omega⟩).1 ≤ w (σ ⟨s + 1, by omega⟩).1 := by
      have hm := hblock.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.le_def])
      have h0 : (⟨s + 0, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) s) hlen⟩ : Fin m) =
          ⟨s, by omega⟩ := Fin.ext (by simp)
      have h1 : (⟨s + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) s) hlen⟩ : Fin m) =
          ⟨s + 1, by omega⟩ := Fin.ext rfl
      rwa [h0, h1] at hm
    have hadj_s : G.Adj (σ ⟨s, by omega⟩).1 (σ ⟨s + 1, by omega⟩).1 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσs_mem hσs1_mem
      rcases hσs_mem with h0 | h0 <;> rcases hσs1_mem with h1 | h1
      · exact False.elim (hσs_ne (h0.trans h1.symm))
      · rw [h0, h1]; exact hadj
      · rw [h0, h1]; exact hadj.symm
      · exact False.elim (hσs_ne (h0.trans h1.symm))
    have hw'_eq_w_off : ∀ j : Fin m, j.1 < s ∨ s + 2 ≤ j.1 → w' (σ j).1 = w (σ j).1 := by
      intro j hj
      have hnotS : σ j ∉ S := by
        rw [hblock.2.1 j]
        omega
      have hnex : (σ j).1 ≠ x := fun h ↦ hnotS (by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (Subtype.ext h))
      have hney : (σ j).1 ≠ y := fun h ↦ hnotS (by
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Subtype.ext h))
      exact shareOn_pair_of_ne hnex hney w
    by_cases hℓ_le_s : ℓ.1 ≤ s
    · -- ℓ ≤ s: split enumSuffix σ ℓ into [ℓ, s) ++ [s, s+1] ++ [s+2, m)
      have hsplit_ℓ : enumSuffix σ ℓ =
          (((List.finRange m).drop ℓ.1).take (s - ℓ.1)).map (fun j ↦ (σ j).1) ++
          [(σ ⟨s, by omega⟩).1, (σ ⟨s + 1, by omega⟩).1] ++
          ((List.finRange m).drop (s + 2)).map (fun j ↦ (σ j).1) := by
        have h1 : (List.finRange m).drop ℓ.1 =
            ((List.finRange m).drop ℓ.1).take (s - ℓ.1) ++ (List.finRange m).drop s := by
          have hdrop : ((List.finRange m).drop ℓ.1).drop (s - ℓ.1) = (List.finRange m).drop s := by
            rw [List.drop_drop]
            congr 1
            omega
          rw [← hdrop]
          exact (List.take_append_drop (s - ℓ.1) ((List.finRange m).drop ℓ.1)).symm
        have h2 : (List.finRange m).drop s =
            ⟨s, by omega⟩ :: ⟨s + 1, by omega⟩ :: (List.finRange m).drop (s + 2) := by
          rw [← List.getElem_cons_drop (as := List.finRange m) (i := s) (by simp; omega)]
          rw [← List.getElem_cons_drop (as := List.finRange m) (i := s + 1) (by simp; omega)]
          simp only [List.getElem_finRange, Fin.cast_mk]
        rw [enumSuffix_def]
        conv_lhs => rw [h1, h2]
        simp only [List.map_append, List.map_cons, List.append_assoc]
        rfl
      set pre := (((List.finRange m).drop ℓ.1).take (s - ℓ.1)).map (fun j ↦ (σ j).1)
      set suf := ((List.finRange m).drop (s + 2)).map (fun j ↦ (σ j).1)
      have hpre_eq : pathTargetFun G v w' pre (w v : ℝ) = pathTargetFun G v w pre (w v : ℝ) := by
        simp only [pre]
        generalize (w v : ℝ) = b
        suffices h : ∀ (l : List (Fin m)), (∀ j ∈ l, j.1 < s) →
            pathTargetFun G v w' (l.map fun j ↦ (σ j).1) b =
              pathTargetFun G v w (l.map fun j ↦ (σ j).1) b from
          h _ fun j hj ↦ by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
            simp only [List.length_take, List.length_drop, List.length_finRange] at hidx
            have : idx < s - ℓ.1 := lt_of_lt_of_le hidx (Nat.min_le_left _ _)
            subst hget
            simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
            omega
        intro l hl
        induction l generalizing b with
        | nil => rfl
        | cons j l ih =>
          rw [List.map_cons, pathTargetFun_cons, pathTargetFun_singleton,
            pathTargetFun_cons, pathTargetFun_singleton,
            hw'_eq_w_off j (Or.inl (hl j List.mem_cons_self))]
          exact ih _ fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
      have hpair_le :
          pathTargetFun G v w' [(σ ⟨s, by omega⟩).1, (σ ⟨s + 1, by omega⟩).1]
            (pathTargetFun G v w pre (w v : ℝ)) ≤
          pathTargetFun G v w [(σ ⟨s, by omega⟩).1, (σ ⟨s + 1, by omega⟩).1]
            (pathTargetFun G v w pre (w v : ℝ)) := by
        have hpair_set : ({x, y} : Set V) = {(σ ⟨s, by omega⟩).1, (σ ⟨s + 1, by omega⟩).1} := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσs_mem hσs1_mem
          rcases hσs_mem with h0 | h0 <;> rcases hσs1_mem with h1 | h1
          · exact False.elim (hσs_ne (h0.trans h1.symm))
          · rw [h0, h1]
          · rw [h0, h1, Set.pair_comm]
          · exact False.elim (hσs_ne (h0.trans h1.symm))
        simp only [w', hpair_set]
        exact pathTargetFun_pair_shareOn_le_of_adj G v w hadj_s hw_s_le _
      have hsuf_eq : ∀ b : ℝ, pathTargetFun G v w' suf b = pathTargetFun G v w suf b := by
        intro b
        simp only [suf]
        suffices h : ∀ (l : List (Fin m)), (∀ j ∈ l, s + 2 ≤ j.1) →
            pathTargetFun G v w' (l.map fun j ↦ (σ j).1) b =
              pathTargetFun G v w (l.map fun j ↦ (σ j).1) b from
          h _ fun j hj ↦ by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
            subst hget
            simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
            omega
        intro l hl
        induction l generalizing b with
        | nil => rfl
        | cons j l ih =>
          rw [List.map_cons, pathTargetFun_cons, pathTargetFun_singleton,
            pathTargetFun_cons, pathTargetFun_singleton,
            hw'_eq_w_off j (Or.inr (hl j List.mem_cons_self))]
          exact ih _ fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
      calc
        phiMax G v w' (w' v : ℝ)
          = phiAt G v w' σ ℓ (w' v : ℝ) :=
            phiMax_eq_phiAt_of_monotone G v w' σ (w' v : ℝ) hmono' ℓ
              (fun j hj ↦ (hleft j hj).le) (fun j hj ↦ hright j hj)
        _ = pathTargetFun G v w' (enumSuffix σ ℓ) (w v : ℝ) := by rw [phiAt_def, hw'v]
        _ = pathTargetFun G v w' suf
              (pathTargetFun G v w' [(σ ⟨s, by omega⟩).1, (σ ⟨s + 1, by omega⟩).1]
                (pathTargetFun G v w' pre (w v : ℝ))) := by
            rw [hsplit_ℓ, pathTargetFun_append, pathTargetFun_append]
        _ = pathTargetFun G v w suf
              (pathTargetFun G v w' [(σ ⟨s, by omega⟩).1, (σ ⟨s + 1, by omega⟩).1]
                (pathTargetFun G v w pre (w v : ℝ))) := by rw [hpre_eq, hsuf_eq]
        _ ≤ pathTargetFun G v w suf
              (pathTargetFun G v w [(σ ⟨s, by omega⟩).1, (σ ⟨s + 1, by omega⟩).1]
                (pathTargetFun G v w pre (w v : ℝ))) :=
            monotone_pathTargetFun G v w suf hpair_le
        _ = pathTargetFun G v w (enumSuffix σ ℓ) (w v : ℝ) := by
            rw [hsplit_ℓ, pathTargetFun_append, pathTargetFun_append]
        _ = phiAt G v w σ ℓ (w v : ℝ) := rfl
        _ ≤ phiMax G v w (w v : ℝ) := phiAt_le_phiMax G v w σ ℓ (w v : ℝ)
    · -- s < ℓ: since w' is constant on {σ s, σ (s+1)}, we must have s + 2 ≤ ℓ
      push Not at hℓ_le_s
      have hs2_le_ℓ : s + 2 ≤ ℓ.1 := by
        have hlt_s : (w' (σ ⟨s, by omega⟩).1 : ℝ) < (w' v : ℝ) := hleft ⟨s, by omega⟩ hℓ_le_s
        have heq_s1 : w' (σ ⟨s + 1, by omega⟩).1 = w' (σ ⟨s, by omega⟩).1 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσs_mem hσs1_mem
          rcases hσs_mem with h0 | h0 <;> rcases hσs1_mem with h1 | h1
          · rw [h0, h1]
          · rw [h0, h1, hw'x, hw'y]
          · rw [h0, h1, hw'x, hw'y]
          · rw [h0, h1]
        by_contra hnot
        have hle1 : ℓ.1 ≤ s + 1 := by omega
        have hge : (w' v : ℝ) ≤ (w' (σ ⟨s + 1, by omega⟩).1 : ℝ) := hright ⟨s + 1, by omega⟩ hle1
        rw [heq_s1] at hge
        linarith
      have hphi_eq : phiAt G v w' σ ℓ (w v : ℝ) = phiAt G v w σ ℓ (w v : ℝ) := by
        simp only [phiAt_def, enumSuffix_def]
        generalize (w v : ℝ) = b
        suffices h : ∀ (l : List (Fin m)), (∀ j ∈ l, s + 2 ≤ j.1) →
            pathTargetFun G v w' (l.map fun j ↦ (σ j).1) b =
              pathTargetFun G v w (l.map fun j ↦ (σ j).1) b from
          h _ fun j hj ↦ by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
            subst hget
            simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
            omega
        intro l hl
        induction l generalizing b with
        | nil => rfl
        | cons j l ih =>
          rw [List.map_cons, pathTargetFun_cons, pathTargetFun_singleton,
            pathTargetFun_cons, pathTargetFun_singleton,
            hw'_eq_w_off j (Or.inr (hl j List.mem_cons_self))]
          exact ih _ fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
      calc
        phiMax G v w' (w' v : ℝ)
          = phiAt G v w' σ ℓ (w' v : ℝ) :=
            phiMax_eq_phiAt_of_monotone G v w' σ (w' v : ℝ) hmono' ℓ
              (fun j hj ↦ (hleft j hj).le) (fun j hj ↦ hright j hj)
        _ = phiAt G v w' σ ℓ (w v : ℝ) := by rw [hw'v]
        _ = phiAt G v w σ ℓ (w v : ℝ) := hphi_eq
        _ ≤ phiMax G v w (w v : ℝ) := phiAt_le_phiMax G v w σ ℓ (w v : ℝ)

/-- Sorted positive-source formula (`\label{prop:main2}`, second equality):
$\phi_w(w(v)) = f_{(x_1, \dots, x_k); w}(w(v))$
for any duplicate-free list `(x₁, ..., x_k)` enumerating `{x | w v < w x}` in non-decreasing
order of `w`. -/
theorem phiMax_eq_pathTargetFun_of_sorted_pos [Fintype V] (G : SimpleGraph V)
    (v : V) (w : V → ℝ≥0) {xs : List V} (hnodup : xs.Nodup)
    (hmem : ∀ x : V, x ∈ xs ↔ w v < w x)
    (hsorted : xs.Pairwise (fun x y ↦ w x ≤ w y)) :
    phiMax G v w (w v : ℝ) = pathTargetFun G v w xs (w v : ℝ) := by
  classical
  set m := Fintype.card V - 1
  let σ : Fin m ≃ OtherVerts V v := sortedOtherEnum v w w ∅
  have hmono := sortedOtherEnum_monotone_w' v w w ∅
  let P_le : Fin m → Prop := fun j ↦ w (σ j).1 ≤ w v
  set n_le := (Finset.univ.filter P_le).card
  let ℓ' : Fin (m + 1) := ⟨n_le,
    Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ P_le).trans_eq (Fintype.card_fin m))⟩
  have hsub_le : ∀ j : Fin m, P_le j → ∀ k : Fin m, k.1 ≤ j.1 → P_le k := fun j hj k hkj ↦
    (hmono hkj).trans hj
  have hleft' : ∀ j : Fin m, j.1 < ℓ'.1 → (w (σ j).1 : ℝ) ≤ (w v : ℝ) := by
    intro j hj
    dsimp only [ℓ'] at hj
    by_contra hnot
    have hnot' : ¬ P_le j := fun h ↦ hnot (by exact_mod_cast h)
    have hsub : Finset.univ.filter P_le ⊆ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge; push Not at hge
      exact hnot' (hsub_le k hk j hge)
    have hle1 : n_le ≤ (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)).card :=
      Finset.card_le_card hsub
    have hle2 : (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)).card ≤ j.1 :=
      (card_fin_filter_lt j).le
    omega
  have hright_strict : ∀ j : Fin m, ℓ'.1 ≤ j.1 → w v < w (σ j).1 := by
    intro j hj
    dsimp only [ℓ'] at hj
    by_contra hnot
    push Not at hnot
    have hle1 := add_one_le_card_filter_of_antitone hsub_le hnot
    omega
  have hphi_eq : phiMax G v w (w v : ℝ) = phiAt G v w σ ℓ' (w v : ℝ) :=
    phiMax_eq_phiAt_of_monotone G v w σ (w v : ℝ) hmono ℓ' hleft'
      fun j hj ↦ by exact_mod_cast (hright_strict j hj).le
  have hperm : (enumSuffix σ ℓ').Perm xs := by
    refine (List.perm_ext_iff_of_nodup (nodup_enumSuffix σ ℓ') hnodup).mpr fun x ↦ ?_
    rw [mem_enumSuffix_iff, hmem]
    constructor
    · rintro ⟨j, hij, rfl⟩
      exact hright_strict j hij
    · intro hlt
      have hxv : x ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hlt
      let j := σ.symm ⟨x, hxv⟩
      have hjx : (σ j).1 = x := by simp [j]
      refine ⟨j, ?_, hjx⟩
      by_contra hlt_l; push Not at hlt_l
      have : (w x : ℝ) ≤ (w v : ℝ) := hjx ▸ hleft' j hlt_l
      have : w x ≤ w v := by exact_mod_cast this
      exact not_lt_of_ge this hlt
  rw [hphi_eq, phiAt_def]
  exact pathTargetFun_eq_of_pairwise_perm G v w hperm
    (pairwise_enumSuffix_of_monotone w σ hmono ℓ') hsorted (w v : ℝ)

/-- Multiple-source upper bound: for every weight distribution `w` on a
finite graph `G` and every `v : V`, $w^*(v) \le \phi_w(w(v))$. -/
theorem maxWeight_le_phiMax [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ≥0) (v : V) :
    maxWeight G w v ≤ phiMax G v w (w v : ℝ) := by
  classical
  rw [← maxEdgeWeight_eq_maxWeight]
  have hbdd : BddAbove ((fun u ↦ (u v : ℝ)) '' edgeShareReachableSet G w) :=
    (bddAbove_eval_shareReachableSet_iff_bddAbove_eval_edgeShareReachableSet G w v).mp
      (bddAbove_eval_shareReachableSet_of_finite G w v)
  rw [maxEdgeWeight_def, csSup_le_iff hbdd
    ((edgeShareReachableSet_nonempty G w).image _)]
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_edgeShareReachableSet_iff, isEdgeShareReachable_def] at hu
  suffices hphi : phiMax G v u (u v : ℝ) ≤ phiMax G v w (w v : ℝ) by
    have h_last : phiAt G v u (sortedOtherEnum v u u ∅)
        (Fin.last (Fintype.card V - 1)) (u v : ℝ) = (u v : ℝ) := phiAt_last _ _ _ _ _
    calc
      (u v : ℝ) = phiAt G v u (sortedOtherEnum v u u ∅)
          (Fin.last (Fintype.card V - 1)) (u v : ℝ) := h_last.symm
      _ ≤ phiMax G v u (u v : ℝ) := phiAt_le_phiMax G v u _ _ _
      _ ≤ phiMax G v w (w v : ℝ) := hphi
  induction hu with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (phiMax_le_of_isEdgeSharingStep v hstep).trans ih

/-- Single-source exact maximum: on a finite connected graph `G`,
starting from `unitWeight r`, the maximum achievable weight at `v` equals
`1 / (d_G(r, v) + 1)`. -/
theorem maxWeight_unitWeight_eq_of_finite [Finite V] {G : SimpleGraph V} (hG : Connected G)
    (r v : V) :
    maxWeight G (unitWeight r) v = 1 / ((G.dist r v : ℝ) + 1) := by
  cases nonempty_fintype V
  classical
  apply le_antisymm
  · by_cases hrv : r = v
    · subst hrv
      have h1 : phiMax G r (unitWeight r) (unitWeight r r : ℝ) =
          pathTargetFun G r (unitWeight r) [] (unitWeight r r : ℝ) := by
        refine phiMax_eq_pathTargetFun_of_sorted_pos G r (unitWeight r) List.nodup_nil ?_
          List.Pairwise.nil
        intro x
        simp only [List.not_mem_nil, unitWeight_self, false_iff, not_lt]
        exact unitWeight_le_one r x
      have hle := maxWeight_le_phiMax G (unitWeight r) r
      rw [h1, pathTargetFun_nil, unitWeight_self] at hle
      simpa using hle
    · have h1 : phiMax G v (unitWeight r) (unitWeight r v : ℝ) =
          pathTargetFun G v (unitWeight r) [r] (unitWeight r v : ℝ) := by
        refine phiMax_eq_pathTargetFun_of_sorted_pos G v (unitWeight r) (List.nodup_singleton r) ?_
          (List.pairwise_singleton _ _)
        intro x
        simp only [List.mem_singleton, unitWeight_of_ne (Ne.symm hrv)]
        by_cases hxr : x = r
        · subst hxr; simp
        · simp [hxr]
      have hle := maxWeight_le_phiMax G (unitWeight r) v
      rw [h1, pathTargetFun_singleton_eq, unitWeight_of_ne (Ne.symm hrv), unitWeight_self] at hle
      simpa using hle
  · obtain ⟨w', hstep, hw'v⟩ := exists_isSharingStep_unitWeight_eq_one_div_dist_add_one hG r v
    rw [← hw'v]
    exact le_maxWeight_of_isShareReachable_of_finite hstep.isShareReachable v

/-! ### 4. Second Proof of the Single-Source Bound via Finite Subgraphs and Finite Stars -/

private lemma exists_finset_edgeSupport_of_isEdgeShareReachable {G : SimpleGraph V}
    {w w' : V → ℝ≥0} (h : IsEdgeShareReachable G w w') :
    ∃ E₀ : Finset (Sym2 V),
      (∀ e ∈ E₀, e ∈ G.edgeSet) ∧
      Relation.ReflTransGen
        (fun u₁ u₂ : V → ℝ≥0 ↦ ∃ x y : V, s(x, y) ∈ E₀ ∧ shareOn {x, y} u₁ = u₂) w w' := by
  classical
  rw [isEdgeShareReachable_def] at h
  induction h with
  | refl => exact ⟨∅, by simp, Relation.ReflTransGen.refl⟩
  | @tail u₁ u₂ _ hstep ih =>
    rcases ih with ⟨E₀, hE₀, hreach⟩
    rcases hstep with ⟨x, y, hadj, rfl⟩
    refine ⟨insert s(x, y) E₀, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he₀
      · exact hadj
      · exact hE₀ e he₀
    · refine Relation.ReflTransGen.tail
        (Relation.ReflTransGen.mono (fun a b ⟨x', y', he', hab⟩ ↦
          ⟨x', y', Finset.mem_insert_of_mem he', hab⟩) _ _ hreach) ?_
      exact ⟨x, y, Finset.mem_insert_self _ _, rfl⟩

/-- Second proof of the single-source edge-reachability upper bound (`\label{thm:main}`,
`lines 606–617`) for arbitrary (possibly infinite) connected graphs `G`: every edge-reachable
distribution from `unitWeight r` satisfies $w(v) \le \frac{1}{d_G(r, v) + 1}$ by reducing to a
finite connected induced subgraph `H` of `G` containing `r`, `v`, and all edges used by the move
sequence, and applying `maxWeight_unitWeight_eq_of_finite` to `H`.
-/
theorem weight_le_one_div_dist_add_one_of_isEdgeShareReachable_via_finite
    {G : SimpleGraph V} (hG : Connected G) (r v : V) {w : V → ℝ≥0}
    (hw : IsEdgeShareReachable G (unitWeight r) w) :
    (w v : ℝ) ≤ 1 / ((G.dist r v : ℝ) + 1) := by
  classical
  obtain ⟨E₀, hE₀_edge, hreach_E₀⟩ := exists_finset_edgeSupport_of_isEdgeShareReachable hw
  let edgeVerts : Finset V := E₀.biUnion fun e ↦ e.toFinset
  have hwalk_fn : ∀ u : V, ∃ p : G.Walk r u, True := fun u ↦
    let ⟨p⟩ := hG r u; ⟨p, trivial⟩
  let baseVerts : Finset V := {r, v} ∪ edgeVerts
  let S : Finset V := baseVerts.biUnion fun u ↦ (hwalk_fn u).choose.support.toFinset
  have hbase_sub_S : baseVerts ⊆ S := by
    intro u hu
    refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
    simp [(hwalk_fn u).choose.end_mem_support]
  have hrS : r ∈ S := hbase_sub_S (by simp [baseVerts])
  have hvS : v ∈ S := hbase_sub_S (by simp [baseVerts])
  let H : SimpleGraph S := G.induce (S : Set V)
  have hH_conn : Connected H := by
    refine (connected_iff_exists_forall_reachable (G := H)).mpr ⟨⟨r, hrS⟩, ?_⟩
    rintro ⟨z, hzS⟩
    obtain ⟨u, hu_base, hz_walk⟩ := Finset.mem_biUnion.mp hzS
    simp only [List.mem_toFinset] at hz_walk
    let p := (hwalk_fn u).choose
    have hp_sub : ∀ y ∈ p.support, y ∈ (S : Set V) := fun y hy ↦ by
      simp only [Finset.mem_coe]
      exact Finset.mem_biUnion.mpr ⟨u, hu_base, List.mem_toFinset.mpr hy⟩
    have hind : H.Reachable ⟨r, hrS⟩ ⟨z, hzS⟩ :=
      ((p.takeUntil z hz_walk).induce (S : Set V) fun y hy ↦
        hp_sub y (p.support_takeUntil_subset_support hz_walk hy)).reachable
    exact hind
  have hreach_H : IsEdgeShareReachable H (unitWeight (⟨r, hrS⟩ : S)) (fun x : S ↦ w x.1) := by
    rw [isEdgeShareReachable_def]
    suffices h : ∀ u : V → ℝ≥0,
        Relation.ReflTransGen
          (fun u₁ u₂ : V → ℝ≥0 ↦ ∃ x y : V, s(x, y) ∈ E₀ ∧ shareOn {x, y} u₁ = u₂)
          (unitWeight r) u →
        Relation.ReflTransGen (IsEdgeSharingStep H)
          (unitWeight (⟨r, hrS⟩ : S)) (fun z : S ↦ u z.1) by
      exact h w hreach_E₀
    intro u hu
    induction hu with
    | refl =>
      have heq : (unitWeight (⟨r, hrS⟩ : S)) = (fun z : S ↦ (unitWeight r) z.1) := by
        ext z
        by_cases hzr : z.1 = r
        · have hz_eq : z = ⟨r, hrS⟩ := Subtype.ext hzr
          subst hz_eq
          simp only [unitWeight_self]
        · have hz_ne : z ≠ ⟨r, hrS⟩ := fun h ↦ hzr (congr_arg Subtype.val h)
          simp [hzr, hz_ne]
      rw [← heq]
    | @tail u₁ u₂ _ hstep ih =>
      rcases hstep with ⟨x, y, he₀, rfl⟩
      have hx_mem_e : x ∈ s(x, y).toFinset := by simp
      have hy_mem_e : y ∈ s(x, y).toFinset := by simp
      have hxS : x ∈ S := hbase_sub_S (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s(x, y), he₀, hx_mem_e⟩))
      have hyS : y ∈ S := hbase_sub_S (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s(x, y), he₀, hy_mem_e⟩))
      have hadj_H : H.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hE₀_edge s(x, y) he₀
      have hadj_G : G.Adj x y := hadj_H
      refine Relation.ReflTransGen.tail ih ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hadj_H, ?_⟩
      ext z
      by_cases hzx : z.1 = x
      · have hz_eq : z = ⟨x, hxS⟩ := Subtype.ext hzx
        subst hz_eq
        have h1 : shareOn ({⟨x, hxS⟩, ⟨y, hyS⟩} : Set S) (fun w' : S ↦ u₁ w'.1) ⟨x, hxS⟩ =
            (u₁ x + u₁ y) / 2 := shareOn_pair_left hadj_H.ne _
        have h2 : shareOn ({x, y} : Set V) u₁ x = (u₁ x + u₁ y) / 2 :=
          shareOn_pair_left hadj_G.ne _
        exact congr_arg NNReal.toReal (h1.trans h2.symm)
      · by_cases hzy : z.1 = y
        · have hz_eq : z = ⟨y, hyS⟩ := Subtype.ext hzy
          subst hz_eq
          have h1 : shareOn ({⟨x, hxS⟩, ⟨y, hyS⟩} : Set S) (fun w' : S ↦ u₁ w'.1) ⟨y, hyS⟩ =
              (u₁ x + u₁ y) / 2 := shareOn_pair_right hadj_H.ne _
          have h2 : shareOn ({x, y} : Set V) u₁ y = (u₁ x + u₁ y) / 2 :=
            shareOn_pair_right hadj_G.ne _
          exact congr_arg NNReal.toReal (h1.trans h2.symm)
        · have hz_ne1 : z ≠ ⟨x, hxS⟩ := fun h ↦ hzx (congr_arg Subtype.val h)
          have hz_ne2 : z ≠ ⟨y, hyS⟩ := fun h ↦ hzy (congr_arg Subtype.val h)
          have h1 : shareOn ({⟨x, hxS⟩, ⟨y, hyS⟩} : Set S) (fun w' : S ↦ u₁ w'.1) z = u₁ z.1 :=
            shareOn_pair_of_ne hz_ne1 hz_ne2 _
          have h2 : shareOn ({x, y} : Set V) u₁ z.1 = u₁ z.1 :=
            shareOn_pair_of_ne hzx hzy _
          exact congr_arg NNReal.toReal (h1.trans h2.symm)
  have hdist_le : G.dist r v ≤ H.dist ⟨r, hrS⟩ ⟨v, hvS⟩ := by
    obtain ⟨q, hq⟩ := (hH_conn ⟨r, hrS⟩ ⟨v, hvS⟩).exists_walk_length_eq_dist
    rw [← hq]
    change G.dist ((Embedding.induce (G := G) (S : Set V)).toHom ⟨r, hrS⟩)
      ((Embedding.induce (G := G) (S : Set V)).toHom ⟨v, hvS⟩) ≤ q.length
    exact (G.dist_le (q.map (Embedding.induce (G := G) (S : Set V)).toHom)).trans_eq
      (SimpleGraph.Walk.length_map _ _)
  have hw_le_H : (w v : ℝ) ≤ maxWeight H (unitWeight (⟨r, hrS⟩ : S)) ⟨v, hvS⟩ :=
    le_maxWeight_of_isShareReachable_of_finite hreach_H.isShareReachable ⟨v, hvS⟩
  rw [maxWeight_unitWeight_eq_of_finite hH_conn] at hw_le_H
  have hden1 : 0 < (G.dist r v : ℝ) + 1 := by positivity
  have hden2 : (G.dist r v : ℝ) + 1 ≤ (H.dist ⟨r, hrS⟩ ⟨v, hvS⟩ : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hdist_le 1
  exact hw_le_H.trans (one_div_le_one_div_of_le hden1 hden2)

private noncomputable def starEdgeMoves (r : V) (xs : List V) :
    List (SharingMove (starGraph r)) := by
  classical
  exact xs.filterMap fun x ↦
    if hxr : r ≠ x then
      some ⟨{r, x}, isSharingSet_pair (starGraph_center_adj hxr)⟩
    else
      none

private lemma applyMoves_starEdgeMoves_center (r : V) (w : V → ℝ≥0)
    (xs : List V) (hxs : ∀ x ∈ xs, x ≠ r) (hnodup : xs.Nodup) :
    (applyMoves (starGraph r) (starEdgeMoves r xs) w r : ℝ) =
      pathTargetFun (starGraph r) r w xs (w r : ℝ) := by
  classical
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    have hxr : r ≠ x := (hxs x List.mem_cons_self).symm
    have hadj : (starGraph r).Adj r x := starGraph_center_adj hxr
    have hdist : (starGraph r).dist x r = 1 := by
      rw [SimpleGraph.dist_comm]; exact dist_eq_one_iff_adj.mpr hadj
    have hval : (shareOn ({r, x} : Set V) w r : ℝ) =
        pathTargetFun (starGraph r) r w [x] (w r : ℝ) := by
      rw [shareOn_pair_left hxr, pathTargetFun_singleton_eq, hdist]
      push_cast
      field_simp
      ring
    have hif : (if h : r ≠ x then
        some ⟨{r, x}, isSharingSet_pair (starGraph_center_adj h)⟩
        else (none : Option (SharingMove (starGraph r)))) =
        some ⟨{r, x}, isSharingSet_pair hadj⟩ := by simp [hxr]
    have hcons : starEdgeMoves r (x :: xs) =
        ⟨{r, x}, isSharingSet_pair hadj⟩ :: starEdgeMoves r xs := by
      simp only [starEdgeMoves, List.filterMap_cons, hif]
    rw [hcons]
    obtain ⟨hx_not_mem, hnodup_xs⟩ := List.nodup_cons.mp hnodup
    have hxs_tail : ∀ y ∈ xs, y ≠ r := fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    have htail_eq : pathTargetFun (starGraph r) r (shareOn ({r, x} : Set V) w) xs
        (pathTargetFun (starGraph r) r w [x] (w r : ℝ)) =
        pathTargetFun (starGraph r) r w xs
        (pathTargetFun (starGraph r) r w [x] (w r : ℝ)) := by
      generalize pathTargetFun (starGraph r) r w [x] (w r : ℝ) = b
      suffices h : ∀ l : List V, (∀ y ∈ l, y ≠ r) → (∀ y ∈ l, y ≠ x) →
          pathTargetFun (starGraph r) r (shareOn ({r, x} : Set V) w) l b =
            pathTargetFun (starGraph r) r w l b from
        h xs hxs_tail fun y hy hxy ↦ hx_not_mem (hxy ▸ hy)
      intro l hl_r hl_x
      induction l generalizing b with
      | nil => rfl
      | cons y ys ihy =>
        rw [pathTargetFun_cons, pathTargetFun_singleton, pathTargetFun_cons,
          pathTargetFun_singleton,
          shareOn_pair_of_ne (hl_r y List.mem_cons_self) (hl_x y List.mem_cons_self) w]
        exact ihy _ (fun z hz ↦ hl_r z (List.mem_cons_of_mem y hz))
          (fun z hz ↦ hl_x z (List.mem_cons_of_mem y hz))
    change (applyMoves (starGraph r) (starEdgeMoves r xs)
      (shareOn ({r, x} : Set V) w) r : ℝ) =
      pathTargetFun (starGraph r) r w xs (pathTargetFun (starGraph r) r w [x] (w r : ℝ))
    rw [ih _ hxs_tail hnodup_xs, hval, htail_eq]

/-- Tightness on finite star graphs: on `starGraph r` centered at
`r : V` (`[Fintype V]`), the upper bound `phiMax (starGraph r) r w (w r)` is attained
equality-wise by sequential edge-sharing moves along the leaves with weight strictly exceeding
`w r`. -/
theorem maxWeight_starGraph_eq_phiMax [Fintype V] (r : V) (w : V → ℝ≥0) :
    maxWeight (starGraph r) w r = phiMax (starGraph r) r w (w r : ℝ) := by
  classical
  apply le_antisymm
  · exact maxWeight_le_phiMax (starGraph r) w r
  · set m := Fintype.card V - 1
    let σ : Fin m ≃ OtherVerts V r := sortedOtherEnum r w w ∅
    let P_le : Fin m → Prop := fun j ↦ w (σ j).1 ≤ w r
    set n_le := (Finset.univ.filter P_le).card
    let ℓ' : Fin (m + 1) := ⟨n_le,
      Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ P_le).trans_eq (Fintype.card_fin m))⟩
    let xs := enumSuffix σ ℓ'
    have hxs_ne : ∀ x ∈ xs, x ≠ r := fun _ hx ↦ mem_enumSuffix_ne σ ℓ' hx
    have hreach : IsShareReachable (starGraph r) w
        (applyMoves (starGraph r) (starEdgeMoves r xs) w) := ⟨starEdgeMoves r xs, rfl⟩
    have hle_max : (applyMoves (starGraph r) (starEdgeMoves r xs) w r : ℝ) ≤
        maxWeight (starGraph r) w r :=
      le_maxWeight_of_isShareReachable_of_finite hreach r
    rw [applyMoves_starEdgeMoves_center r w xs hxs_ne (nodup_enumSuffix σ ℓ')] at hle_max
    have hmono := sortedOtherEnum_monotone_w' r w w ∅
    have hsub_le : ∀ j : Fin m, P_le j → ∀ k : Fin m, k.1 ≤ j.1 → P_le k := fun j hj k hkj ↦
      (hmono hkj).trans hj
    have hleft' : ∀ j : Fin m, j.1 < ℓ'.1 → w (σ j).1 ≤ w r := by
      intro j hj
      dsimp only [ℓ'] at hj
      by_contra hnot
      have hsub : Finset.univ.filter P_le ⊆ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hge; push Not at hge
        exact hnot (hsub_le k hk j hge)
      have hle1 : n_le ≤ (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)).card :=
        Finset.card_le_card hsub
      have hle2 : (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1)).card ≤ j.1 :=
        (card_fin_filter_lt j).le
      omega
    have hright_strict : ∀ j : Fin m, ℓ'.1 ≤ j.1 → w r < w (σ j).1 := by
      intro j hj
      dsimp only [ℓ'] at hj
      by_contra hnot; push Not at hnot
      have hle1 := add_one_le_card_filter_of_antitone hsub_le hnot
      omega
    have hphi_eq : phiMax (starGraph r) r w (w r : ℝ) =
        pathTargetFun (starGraph r) r w xs (w r : ℝ) := by
      refine phiMax_eq_pathTargetFun_of_sorted_pos (starGraph r) r w (nodup_enumSuffix σ ℓ')
        ?_ (pairwise_enumSuffix_of_monotone w σ hmono ℓ')
      intro x
      rw [mem_enumSuffix_iff]
      constructor
      · rintro ⟨j, hij, rfl⟩
        exact hright_strict j hij
      · intro hlt
        have hxr : x ≠ r := fun h ↦ by subst h; exact lt_irrefl _ hlt
        let j := σ.symm ⟨x, hxr⟩
        have hjx : (σ j).1 = x := by simp [j]
        refine ⟨j, ?_, hjx⟩
        by_contra hlt_l; push Not at hlt_l
        have : w x ≤ w r := hjx ▸ hleft' j hlt_l
        exact not_lt_of_ge this hlt
    rw [hphi_eq]
    exact hle_max

/-- Explicit cascade tightness on finite star graphs: on `starGraph r`
centered at `r : V`, $w^*(r) = \phi_w(w(r)) = f_{(x_1, \dots, x_k); w}(w(r))$ for any
non-decreasing duplicate-free list `(x₁, ..., x_k)` of vertices with weight strictly exceeding
`w r`. -/
theorem maxWeight_starGraph_eq_pathTargetFun [Finite V] (r : V) (w : V → ℝ≥0)
    {xs : List V} (hnodup : xs.Nodup)
    (hmem : ∀ x : V, x ∈ xs ↔ w r < w x)
    (hsorted : xs.Pairwise (fun x y ↦ w x ≤ w y)) :
    maxWeight (starGraph r) w r = pathTargetFun (starGraph r) r w xs (w r : ℝ) := by
  cases nonempty_fintype V
  classical
  exact (maxWeight_starGraph_eq_phiMax r w).trans
    (phiMax_eq_pathTargetFun_of_sorted_pos (starGraph r) r w hnodup hmem hsorted)

end MultipleSourceBound

end Papers.arxiv_2405_15353
