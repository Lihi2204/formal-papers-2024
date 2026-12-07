module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v2, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.Preparations

import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Directed Alternating-Trail Augmentation and Menger Hindrance Extraction

Self-contained proofs under standard Lean axioms of the two directed augmenting-trail lemmas
(`lem: no aug hind` and `lem: augmenting mass`) of Attila Joó,
*Hindrance from a wasteful partial linkage* (`arXiv:2410.19583v2`, Section 3.1):

1. **Alternating-trail extensions (`snoc_forward`, `snoc_backward`)**: extending an
   `L`-alternating trail forward to a new vertex or backward along a path `P ∈ L.P`.
2. **No-augmenting-trail hindrance (`isHindered_of_no_augmentingTrail`)**: if `L.hatA.Nonempty`
   and no augmenting trail exists in `L`, then choosing `v_P` to be the last vertex of `P ∈ L.P`
   reachable by an `L`-alternating trail (or `P.inVert` if none) yields an `AB`-separator
   `S = {v_P | P ∈ L.P}` and initial-segment hindrance `ℋ` witnessing `IsHindered L.toWeb`.
3. **Strongly disjoint augmentation (`exists_partialLinkage_augmenting`)**: if `𝒯` is a set of
   strongly disjoint `L`-augmenting trails, then there exists a partial linkage `Q` in `L.toWeb`
   with `inSet Q = inSet L.P ∪ inSet 𝒯` and `terSet Q = terSet L.P ∪ terSet 𝒯`, proved under
   standard Lean axioms by applying finite set-to-set Menger duality (`TauCeti`) inside each
   disjoint component `V(pathsMeeting L T) ∪ V(T)`.

## Main declarations

- `Papers.arxiv_2410_19583.IsAlternatingTrail.snoc_forward`
- `Papers.arxiv_2410_19583.IsAlternatingTrail.snoc_backward`
- `Papers.arxiv_2410_19583.isHindered_of_no_augmentingTrail`
- `Papers.arxiv_2410_19583.exists_partialLinkage_augmenting`

## Source correspondence

- Section 3.1 (`arXiv:2410.19583v2`, `lem: no aug hind`): `isHindered_of_no_augmentingTrail`.
- Section 3.1 (`arXiv:2410.19583v2`, `lem: augmenting mass`): `exists_partialLinkage_augmenting`.

## Formalization Notes

None. Both `lem: no aug hind` and `lem: augmenting mass` are proved in full under standard Lean
axioms rather than relying on external undirected-graph textbook citations.
-/

@[expose] public section

namespace Papers.arxiv_2410_19583

open Cardinal Set

universe u

/-! ### 1. Alternating-Trail Extension Helpers -/

section AltExtensions

variable {V : Type u}

private lemma getElem_snoc_left {T : Trail V} {v : V} {k : ℕ} (hk : k < T.verts.length)
    {hk' : k < (T.snoc v).verts.length} :
    (T.snoc v).verts[k] = T.verts[k] := by
  simp only [Trail.verts_snoc]
  exact List.getElem_append_left hk

private lemma getElem_snoc_last {T : Trail V} {v : V}
    {hk' : T.verts.length < (T.snoc v).verts.length} :
    (T.snoc v).verts[T.verts.length] = v := by
  simp [Trail.verts_snoc]

private lemma notMem_vertSet_altRepeatCond_snoc {L : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail L T) {v : V} (hvnot : v ∉ T.vertSet) :
    AltRepeatCond L (T.snoc v) := by
  intro i j hi hj hij heq
  have hi_len : i < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hi
  have hj_len : j < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hj
  by_cases hj_last : j = T.verts.length
  · subst hj_last
    have hiT : i < T.verts.length := by omega
    rw [getElem_snoc_left hiT, getElem_snoc_last] at heq
    exact (hvnot (Trail.mem_vertSet_iff.mpr (heq ▸ List.getElem_mem hiT))).elim
  · have hiT : i < T.verts.length := by omega
    have hjT : j < T.verts.length := by omega
    rw [getElem_snoc_left hiT, getElem_snoc_left hjT] at heq
    have hrep := hT.repeatCond i j hiT hjT hij heq
    rw [getElem_snoc_left hiT]
    exact ⟨hrep.1, by simp [Trail.verts_snoc]; omega⟩

private lemma goBackCond_snoc_lt {L : PartiallyLinkedWeb V} {T : Trail V} (hG : AltGoBackCond L T)
    {v : V} {i : ℕ} (hi0 : 0 < i) (hiT : i + 1 < T.verts.length)
    (hvP : (T.snoc v).verts[i]'(by simp [Trail.verts_snoc]; omega) ∈ trailVertSet L.P)
    (hfwd : L.revDigraph.Adj
        ((T.snoc v).verts[i - 1]'(by simp [Trail.verts_snoc]; omega))
        ((T.snoc v).verts[i]'(by simp [Trail.verts_snoc]; omega)) ∧
      L.D.Adj
        ((T.snoc v).verts[i - 1]'(by simp [Trail.verts_snoc]; omega))
        ((T.snoc v).verts[i]'(by simp [Trail.verts_snoc]; omega))) :
    L.revDigraph.Adj
        ((T.snoc v).verts[i]'(by simp [Trail.verts_snoc]; omega))
        ((T.snoc v).verts[i + 1]'(by simp [Trail.verts_snoc]; omega)) ∧
      ¬ L.D.Adj
        ((T.snoc v).verts[i]'(by simp [Trail.verts_snoc]; omega))
        ((T.snoc v).verts[i + 1]'(by simp [Trail.verts_snoc]; omega)) := by
  have him1 : i - 1 < T.verts.length := by omega
  have hi_lt : i < T.verts.length := by omega
  rw [getElem_snoc_left him1, getElem_snoc_left hi_lt] at hfwd
  rw [getElem_snoc_left hi_lt] at hvP
  rw [getElem_snoc_left hi_lt, getElem_snoc_left hiT]
  exact hG i hi0 hiT hvP hfwd

/-- Forward one-step extension of an `L`-alternating trail `T` to a fresh vertex `v ∉ T.vertSet`
via a forward arc `(T.terVert, v) ∈ E* ∩ E`, whenever arriving at `T.terVert ∈ trailVertSet L.P`
(if applicable) happened via a backward arc. -/
theorem IsAlternatingTrail.snoc_forward {L : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail L T) {v : V} (hvnot : v ∉ T.vertSet)
    (hnot_in : T.terVert ∈ trailVertSet L.P →
      ∃ hpos : 0 < T.verts.length - 1,
        ¬ L.D.Adj T.verts[T.verts.length - 1 - 1] T.verts[T.verts.length - 1])
    (hadj : L.D.Adj T.terVert v) (hnotP : (T.terVert, v) ∉ trailArcSet L.P) :
    IsAlternatingTrail L (T.snoc v) := by
  rw [isAlternatingTrail_iff]
  have hrev : L.revDigraph.Adj T.terVert v := Or.inl ⟨hadj, hnotP⟩
  have hfresh : (T.terVert, v) ∉ T.arcSet := by
    intro he
    exact hvnot (Trail.vertSet_of_mem_arcSet he).2
  refine ⟨hT.isTrail.snoc hrev hfresh, by simpa using hT.inVert_mem_hatA,
    notMem_vertSet_altRepeatCond_snoc hT hvnot, ?_⟩
  intro i hi0 hi' hvP hfwd
  have hi_len : i + 1 < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hi'
  by_cases hi_last : i = T.verts.length - 1
  · subst hi_last
    have hlen : T.verts.length - 1 < T.verts.length :=
      Nat.sub_lt T.verts_pos_length Nat.one_pos
    rw [getElem_snoc_left hlen, ← Trail.terVert_eq_getLast_idx] at hvP
    obtain ⟨hpos, hback⟩ := hnot_in hvP
    have him1_lt : T.verts.length - 1 - 1 < T.verts.length := by omega
    rw [getElem_snoc_left him1_lt, getElem_snoc_left hlen] at hfwd
    exact (hback hfwd.2).elim
  · exact goBackCond_snoc_lt hT.goBackCond hi0
      (by have := T.verts_pos_length; omega) hvP hfwd

/-- Extending an `L`-alternating trail `T` along a fresh backward arc `(T.terVert, v) ∈ E* \ E`
when `v ∉ T.vertSet` always yields an `L`-alternating trail. -/
theorem IsAlternatingTrail.snoc_backward {L : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail L T) {v : V} (hvnot : v ∉ T.vertSet)
    (hrev_arc : (v, T.terVert) ∈ trailArcSet L.P) :
    IsAlternatingTrail L (T.snoc v) := by
  rw [isAlternatingTrail_iff]
  have hrev : L.revDigraph.Adj T.terVert v := Or.inr hrev_arc
  have hfresh : (T.terVert, v) ∉ T.arcSet := by
    intro he
    exact hvnot (Trail.vertSet_of_mem_arcSet he).2
  refine ⟨hT.isTrail.snoc hrev hfresh, by simpa using hT.inVert_mem_hatA,
    notMem_vertSet_altRepeatCond_snoc hT hvnot, ?_⟩
  intro i hi0 hi' hvP hfwd
  have hi_len : i + 1 < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hi'
  by_cases hi_last : i = T.verts.length - 1
  · subst hi_last
    have hlen : T.verts.length - 1 < T.verts.length :=
      Nat.sub_lt T.verts_pos_length Nat.one_pos
    have hidx : T.verts.length - 1 + 1 = T.verts.length := by
      have := T.verts_pos_length; omega
    rw [getElem_snoc_left hlen, ← Trail.terVert_eq_getLast_idx]
    have hget_last : (T.snoc v).verts[T.verts.length - 1 + 1] = v := by
      simp [Trail.verts_snoc, hidx]
    rw [hget_last]
    exact (L.revDigraph_backward_iff T.terVert v).mpr hrev_arc
  · exact goBackCond_snoc_lt hT.goBackCond hi0
      (by have := T.verts_pos_length; omega) hvP hfwd

end AltExtensions

/-! ### 2. Hindrance from Absence of Augmenting Trails (`isHindered_of_no_augmentingTrail`) -/

section Lemma3_2

variable {V : Type u}

private noncomputable def lastReachIdx (L : PartiallyLinkedWeb V) (P : Trail V) : ℕ := by
  classical
  let pred : ℕ → Prop := fun k ↦
    ∃ hk : k < P.verts.length,
      (k = 0 ∨ ∃ T : Trail V, IsAlternatingTrail L T ∧ T.terVert = P.verts[k])
  exact if h : ∃ k, pred k then
    Finset.max' ((Finset.range P.verts.length).filter pred)
      (by
        obtain ⟨k, hk⟩ := h
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hk⟩⟩)
  else 0

private lemma lastReachIdx_lt (L : PartiallyLinkedWeb V) (P : Trail V) :
    lastReachIdx L P < P.verts.length := by
  classical
  dsimp only [lastReachIdx]
  split_ifs with h
  · have hmem := Finset.max'_mem ((Finset.range P.verts.length).filter fun k ↦
      ∃ hk : k < P.verts.length,
        (k = 0 ∨ ∃ T : Trail V, IsAlternatingTrail L T ∧ T.terVert = P.verts[k]))
      (by obtain ⟨k, hk⟩ := h; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hk⟩⟩)
    exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  · exact P.verts_pos_length

private lemma lastReachIdx_spec (L : PartiallyLinkedWeb V) (P : Trail V) :
    lastReachIdx L P = 0 ∨
      ∃ T : Trail V, IsAlternatingTrail L T ∧
        T.terVert = P.verts[lastReachIdx L P]'(lastReachIdx_lt L P) := by
  classical
  dsimp only [lastReachIdx]
  split_ifs with h
  · have hmem := Finset.max'_mem ((Finset.range P.verts.length).filter fun k ↦
      ∃ hk : k < P.verts.length,
        (k = 0 ∨ ∃ T : Trail V, IsAlternatingTrail L T ∧ T.terVert = P.verts[k]))
      (by obtain ⟨k, hk⟩ := h; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hk⟩⟩)
    rcases (Finset.mem_filter.mp hmem).2 with ⟨_, h0 | hex⟩
    · exact Or.inl h0
    · exact Or.inr hex
  · exact Or.inl rfl

private lemma le_lastReachIdx_of_altReach (L : PartiallyLinkedWeb V) (P : Trail V)
    {k : ℕ} (hk : k < P.verts.length)
    (hreach : ∃ T : Trail V, IsAlternatingTrail L T ∧ T.terVert = P.verts[k]) :
    k ≤ lastReachIdx L P := by
  classical
  let pred : ℕ → Prop := fun m ↦
    ∃ hm : m < P.verts.length,
      (m = 0 ∨ ∃ T : Trail V, IsAlternatingTrail L T ∧ T.terVert = P.verts[m])
  have hpred : pred k := ⟨hk, Or.inr hreach⟩
  have hmem : k ∈ (Finset.range P.verts.length).filter pred :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hpred⟩
  have hle : k ≤ Finset.max' ((Finset.range P.verts.length).filter pred) ⟨k, hmem⟩ :=
    Finset.le_max' _ k hmem
  dsimp only [lastReachIdx]
  split_ifs with h
  · exact hle
  · exact (h ⟨k, hpred⟩).elim

/-- An almost-alternating trail `T` ending at `v`:
- `T` is a trail in `L.revDigraph` starting in `L.hatA`;
- every non-terminal repeated vertex lies in `trailVertSet L.P`;
- `T` satisfies `AltGoBackCond L T`;
- if `T.terVert ∈ trailVertSet L.P`, then `T` is nontrivial and its last arc is backward
  (and hence `T.terVert` may repeat an earlier vertex in `T`, because appending a forward arc
  or terminating at a non-repeated prefix makes it a genuine alternating trail). -/
private def AlmostAltTrail (L : PartiallyLinkedWeb V) (T : Trail V) : Prop :=
  IsTrail L.revDigraph T ∧ T.inVert ∈ L.hatA ∧
    (∀ (i j : ℕ) (hi : i < T.verts.length) (hj : j + 1 < T.verts.length),
      i < j → T.verts[i] = T.verts[j] → T.verts[i] ∈ trailVertSet L.P) ∧
    (∀ (i : ℕ) (hi : i + 1 < T.verts.length),
      T.verts[i] = T.terVert → T.terVert ∈ trailVertSet L.P) ∧
    AltGoBackCond L T

private def CanExitForward (L : PartiallyLinkedWeb V) (v : V) : Prop :=
  ∃ T : Trail V, AlmostAltTrail L T ∧ T.terVert = v ∧
    (v ∈ trailVertSet L.P →
      ∃ hpos : 0 < T.verts.length - 1,
        ¬ L.D.Adj T.verts[T.verts.length - 1 - 1] T.verts[T.verts.length - 1])

private lemma IsAlternatingTrail.almostAltTrail {L : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail L T) : AlmostAltTrail L T := by
  rw [isAlternatingTrail_iff] at hT
  refine ⟨hT.1, hT.2.1, fun i j hi hj hij heq ↦
    (hT.2.2.1 i j hi (by omega) hij heq).1, fun i hi heq ↦ ?_, hT.2.2.2⟩
  exfalso
  exact (hT.2.2.1 i (T.verts.length - 1) (by omega) (Nat.sub_lt T.verts_pos_length Nat.one_pos)
    (by omega) (by rw [← Trail.terVert_eq_getLast_idx]; exact heq)).2 rfl

private lemma almostAltTrail_prefixUpTo {L : PartiallyLinkedWeb V} {T : Trail V}
    (hT : AlmostAltTrail L T) {k : ℕ} (hk : k + 1 < T.verts.length) :
    AlmostAltTrail L (T.prefixUpTo k) := by
  have hlen : (T.prefixUpTo k).verts.length = k + 1 := by
    rw [Trail.verts_prefixUpTo, List.length_take]; omega
  refine ⟨hT.1.prefixUpTo k, by simpa using hT.2.1, ?_, ?_, ?_⟩
  · intro i j hi hj hij heq
    rw [hlen] at hi hj
    have hiT : i < T.verts.length := by omega
    have hjT : j + 1 < T.verts.length := by omega
    have hgi : (T.prefixUpTo k).verts[i] = T.verts[i] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    have hgj : (T.prefixUpTo k).verts[j] = T.verts[j] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    rw [hgi, hgj] at heq
    rw [hgi]
    exact hT.2.2.1 i j hiT hjT hij heq
  · intro i hi heq
    rw [hlen] at hi
    rw [Trail.terVert_prefixUpTo T (by omega : k < T.verts.length)] at heq ⊢
    have hgi : (T.prefixUpTo k).verts[i] = T.verts[i] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    rw [hgi] at heq
    rw [← heq]
    exact hT.2.2.1 i k (by omega) hk (by omega) heq
  · intro i hi0 hi' hvP hfwd
    rw [hlen] at hi'
    have hiT : i + 1 < T.verts.length := by omega
    have hgim1 : (T.prefixUpTo k).verts[i - 1] = T.verts[i - 1] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    have hgi : (T.prefixUpTo k).verts[i] = T.verts[i] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    have hgip1 : (T.prefixUpTo k).verts[i + 1] = T.verts[i + 1] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    rw [hgim1, hgi] at hfwd
    rw [hgi] at hvP
    rw [hgi, hgip1]
    exact hT.2.2.2.2 i hi0 hiT hvP hfwd

private lemma getElem_prefixUpTo {T : Trail V} {k i : ℕ} (hi : i ≤ k)
    {hk : k < T.verts.length} {hi' : i < (T.prefixUpTo k).verts.length} :
    (T.prefixUpTo k).verts[i] = T.verts[i] := by
  simp [Trail.verts_prefixUpTo, List.getElem_take]

private lemma isAlternatingTrail_of_almostAltTrail {L : PartiallyLinkedWeb V} {T : Trail V}
    (hT : AlmostAltTrail L T) :
    ∃ T' : Trail V, IsAlternatingTrail L T' ∧ T'.terVert = T.terVert := by
  by_cases hrep : ∃ (i : ℕ) (hi : i + 1 < T.verts.length), T.verts[i] = T.terVert
  · have hne : (T.vertSet ∩ {T.terVert}).Nonempty := ⟨T.terVert, T.terVert_mem_vertSet, rfl⟩
    set k := T.firstIndexIn {T.terVert} hne
    have hk_lt : k < T.verts.length := T.firstIndexIn_lt {T.terVert} hne
    have hk_not_last : k + 1 < T.verts.length := by
      obtain ⟨i, hi, hiv⟩ := hrep
      have hik : k ≤ i := by
        by_contra hlt
        exact (T.verts_notMem_of_lt_firstIndexIn {T.terVert} hne (by omega)) hiv
      omega
    have hpre := almostAltTrail_prefixUpTo hT hk_not_last
    have hlen : (T.prefixUpTo k).verts.length = k + 1 := by
      rw [Trail.verts_prefixUpTo, List.length_take]; omega
    refine ⟨T.prefixUpTo k, isAlternatingTrail_iff.mpr ⟨hpre.1, hpre.2.1, ?_, hpre.2.2.2.2⟩, ?_⟩
    · intro i j hi hj hij heq
      have hi' : i ≤ k := by rw [hlen] at hi; omega
      have hj' : j ≤ k := by rw [hlen] at hj; omega
      by_cases hj_last : j = k
      · subst hj_last
        rw [getElem_prefixUpTo hi' (hk := hk_lt),
          getElem_prefixUpTo (le_refl _) (hk := hk_lt)] at heq
        have hmem : T.verts[k] ∈ ({T.terVert} : Set V) :=
          T.verts_firstIndexIn_mem {T.terVert} hne
        have hnot : T.verts[i] ∉ ({T.terVert} : Set V) :=
          T.verts_notMem_of_lt_firstIndexIn {T.terVert} hne hij
        exact (hnot (heq ▸ hmem)).elim
      · have hrep' := hpre.2.2.1 i j hi (by rw [hlen]; omega) hij heq
        exact ⟨hrep', by rw [hlen]; omega⟩
    · exact Trail.terVert_initialSegmentTo_mem T {T.terVert} hne
  · refine ⟨T, isAlternatingTrail_iff.mpr ⟨hT.1, hT.2.1, ?_, hT.2.2.2.2⟩, rfl⟩
    intro i j hi hj hij heq
    by_cases hj_last : j = T.verts.length - 1
    · subst hj_last
      have hlt : i + 1 < T.verts.length := by omega
      rw [← Trail.terVert_eq_getLast_idx] at heq
      exact (hrep ⟨i, hlt, heq⟩).elim
    · exact ⟨hT.2.2.1 i j hi (by omega) hij heq, hj_last⟩

private lemma canExitForward_implies_altReach {L : PartiallyLinkedWeb V} {v : V}
    (h : CanExitForward L v) :
    ∃ T : Trail V, IsAlternatingTrail L T ∧ T.terVert = v := by
  obtain ⟨T, hT, rfl, _⟩ := h
  exact isAlternatingTrail_of_almostAltTrail hT

private lemma almostAltTrail_snoc_forward {L : PartiallyLinkedWeb V} {T : Trail V}
    (hT : AlmostAltTrail L T)
    (hguard : T.terVert ∈ trailVertSet L.P →
      ∃ hpos : 0 < T.verts.length - 1,
        ¬ L.D.Adj T.verts[T.verts.length - 1 - 1] T.verts[T.verts.length - 1])
    {v : V} (hvnot : v ∉ T.vertSet) (hadj : L.D.Adj T.terVert v)
    (hnotP : (T.terVert, v) ∉ trailArcSet L.P) :
    IsAlternatingTrail L (T.snoc v) := by
  rw [isAlternatingTrail_iff]
  have hrev : L.revDigraph.Adj T.terVert v := Or.inl ⟨hadj, hnotP⟩
  have hfresh : (T.terVert, v) ∉ T.arcSet := fun he ↦ hvnot (Trail.vertSet_of_mem_arcSet he).2
  refine ⟨hT.1.snoc hrev hfresh, by simpa using hT.2.1, ?_, ?_⟩
  · intro i j hi hj hij heq
    have hi_len : i < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hi
    have hj_len : j < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hj
    by_cases hj_last : j = T.verts.length
    · subst hj_last
      have hiT : i < T.verts.length := by omega
      rw [getElem_snoc_left hiT, getElem_snoc_last] at heq
      exact (hvnot (Trail.mem_vertSet_iff.mpr (heq ▸ List.getElem_mem hiT))).elim
    · have hiT : i < T.verts.length := by omega
      have hjT : j < T.verts.length := by omega
      rw [getElem_snoc_left hiT, getElem_snoc_left hjT] at heq
      have hmem : T.verts[i] ∈ trailVertSet L.P := by
        by_cases hj_prev : j = T.verts.length - 1
        · subst hj_prev
          rw [← Trail.terVert_eq_getLast_idx] at heq
          rw [heq]
          exact hT.2.2.2.1 i (by omega) heq
        · exact hT.2.2.1 i j hiT (by omega) hij heq
      rw [getElem_snoc_left hiT]
      exact ⟨hmem, by simp [Trail.verts_snoc]; omega⟩
  · intro i hi0 hi' hvP hfwd
    have hi_len : i + 1 < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hi'
    by_cases hi_last : i = T.verts.length - 1
    · subst hi_last
      have hlen : T.verts.length - 1 < T.verts.length :=
        Nat.sub_lt T.verts_pos_length Nat.one_pos
      rw [getElem_snoc_left hlen, ← Trail.terVert_eq_getLast_idx] at hvP
      obtain ⟨hpos, hback⟩ := hguard hvP
      have him1_lt : T.verts.length - 1 - 1 < T.verts.length := by omega
      rw [getElem_snoc_left him1_lt, getElem_snoc_left hlen] at hfwd
      exact (hback hfwd.2).elim
    · have hiT : i + 1 < T.verts.length := by have := T.verts_pos_length; omega
      have him1 : i - 1 < T.verts.length := by omega
      have hi_lt : i < T.verts.length := by omega
      rw [getElem_snoc_left him1, getElem_snoc_left hi_lt] at hfwd
      rw [getElem_snoc_left hi_lt] at hvP
      rw [getElem_snoc_left hi_lt, getElem_snoc_left hiT]
      exact hT.2.2.2.2 i hi0 hiT hvP hfwd

private lemma altReach_step_forward {L : PartiallyLinkedWeb V} {u v : V}
    (hu : CanExitForward L u) (hadj : L.D.Adj u v) (hnotP : (u, v) ∉ trailArcSet L.P) :
    ∃ T' : Trail V, IsAlternatingTrail L T' ∧ T'.terVert = v := by
  obtain ⟨T, hT, rfl, hguard⟩ := hu
  by_cases hv : v ∈ T.vertSet
  · have hne : (T.vertSet ∩ {v}).Nonempty := ⟨v, hv, rfl⟩
    set k := T.firstIndexIn {v} hne
    have hk_lt : k < T.verts.length := T.firstIndexIn_lt {v} hne
    have hk_ne : k ≠ T.verts.length - 1 := by
      intro heq
      have hvk : T.verts[k] = v := T.verts_firstIndexIn_mem {v} hne
      have hlast : T.verts[T.verts.length - 1]'(Nat.sub_lt T.verts_pos_length Nat.one_pos) =
          T.terVert := (Trail.terVert_eq_getLast_idx T).symm
      have heqv : T.verts[k] = T.verts[T.verts.length - 1] := by simp [heq]
      rw [hvk, hlast] at heqv
      rw [heqv] at hadj
      exact L.isOriented hadj hadj
    have hpre := almostAltTrail_prefixUpTo hT (by omega : k + 1 < T.verts.length)
    have hlen : (T.prefixUpTo k).verts.length = k + 1 := by
      rw [Trail.verts_prefixUpTo, List.length_take]; omega
    refine ⟨T.prefixUpTo k, isAlternatingTrail_iff.mpr ⟨hpre.1, hpre.2.1, ?_, hpre.2.2.2.2⟩, ?_⟩
    · intro i j hi hj hij heq
      have hi' : i ≤ k := by rw [hlen] at hi; omega
      have hj' : j ≤ k := by rw [hlen] at hj; omega
      by_cases hj_last : j = k
      · subst hj_last
        rw [getElem_prefixUpTo hi' (hk := hk_lt),
          getElem_prefixUpTo (le_refl _) (hk := hk_lt)] at heq
        have hmem : T.verts[k] ∈ ({v} : Set V) := T.verts_firstIndexIn_mem {v} hne
        have hnot : T.verts[i] ∉ ({v} : Set V) := T.verts_notMem_of_lt_firstIndexIn {v} hne hij
        exact (hnot (heq ▸ hmem)).elim
      · have hrep' := hpre.2.2.1 i j hi (by rw [hlen]; omega) hij heq
        exact ⟨hrep', by rw [hlen]; omega⟩
    · exact Trail.terVert_initialSegmentTo_mem T {v} hne
  · exact ⟨T.snoc v, almostAltTrail_snoc_forward hT hguard hv hadj hnotP, by simp⟩

private lemma canExitForward_backward_step {L : PartiallyLinkedWeb V} {P : Trail V}
    (hP : P ∈ L.P) {j : ℕ} (hj : j + 1 < P.verts.length)
    (hreach : ∃ T : Trail V, AlmostAltTrail L T ∧ T.terVert = P.verts[j + 1]) :
    CanExitForward L P.verts[j] := by
  obtain ⟨T, hT, hter⟩ := hreach
  have hP_xy := isXYPath_iff.mp (L.isPartialLinkage.1 P hP)
  have hadjP : L.D.Adj P.verts[j] P.verts[j + 1] :=
    List.isChain_iff_getElem.mp hP_xy.1.1.1 j hj
  have harcP : (P.verts[j], P.verts[j + 1]) ∈ trailArcSet L.P := by
    refine mem_trailArcSet_iff.mpr ⟨P, hP, ?_⟩
    rw [Trail.mem_arcSet_iff, Trail.arcList_def]
    have hlen : j < (P.verts.zip P.verts.tail).length := by
      rw [List.length_zip, List.length_tail]; omega
    have hzip : (P.verts.zip P.verts.tail)[j] = (P.verts[j], P.verts[j + 1]) := by
      rw [List.getElem_zip, List.getElem_tail]
    exact hzip ▸ List.getElem_mem hlen
  have hback_rev : L.revDigraph.Adj P.verts[j + 1] P.verts[j] := Or.inr harcP
  have hnot_D : ¬ L.D.Adj P.verts[j + 1] P.verts[j] :=
    fun h ↦ L.isOriented hadjP h
  by_cases harcT : (P.verts[j + 1], P.verts[j]) ∈ T.arcSet
  · rw [Trail.mem_arcSet_iff, Trail.arcList_def] at harcT
    obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp harcT
    rw [List.length_zip, List.length_tail] at hr
    have hr1 : r + 1 < T.verts.length := by omega
    have hget : T.verts[r] = P.verts[j + 1] ∧ T.verts[r + 1] = P.verts[j] := by
      have hzip : (T.verts.zip T.verts.tail)[r] =
          (T.verts[r]'(by omega), T.verts.tail[r]'(by rw [List.length_tail]; omega)) :=
        List.getElem_zip
      rw [hzip, List.getElem_tail] at hre
      exact Prod.ext_iff.mp hre
    have hr_not_last : r + 1 < T.verts.length - 1 := by
      by_contra hge
      have hreq : r + 1 = T.verts.length - 1 := by omega
      have hter_eq : T.verts[r + 1] = T.terVert := by
        rw [Trail.terVert_eq_getLast_idx]; congr 1
      rw [hget.2, hter] at hter_eq
      have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
      have hfin : (⟨j, by omega⟩ : Fin P.verts.length) = ⟨j + 1, hj⟩ :=
        hinj (show P.verts[(⟨j, by omega⟩ : Fin P.verts.length)] =
            P.verts[(⟨j + 1, hj⟩ : Fin P.verts.length)] from hter_eq)
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      omega
    have hpre := almostAltTrail_prefixUpTo hT (by omega : (r + 1) + 1 < T.verts.length)
    have hlen : (T.prefixUpTo (r + 1)).verts.length = r + 2 := by
      rw [Trail.verts_prefixUpTo, List.length_take]; omega
    refine ⟨T.prefixUpTo (r + 1), hpre, ?_, fun _ ↦ ⟨by rw [hlen]; omega, ?_⟩⟩
    · rw [Trail.terVert_prefixUpTo T hr1, hget.2]
    · have h0 : (T.prefixUpTo (r + 1)).verts[(T.prefixUpTo (r + 1)).verts.length - 1 - 1] =
          T.verts[r] := by
        have hk0 : (T.prefixUpTo (r + 1)).verts.length - 1 - 1 = r := by rw [hlen]; omega
        rw [getElem_prefixUpTo (by omega : (T.prefixUpTo (r + 1)).verts.length - 1 - 1 ≤ r + 1)
          (hk := hr1)]
        congr 1
      have h1 : (T.prefixUpTo (r + 1)).verts[(T.prefixUpTo (r + 1)).verts.length - 1] =
          T.verts[r + 1] := by
        have hk1 : (T.prefixUpTo (r + 1)).verts.length - 1 = r + 1 := by rw [hlen]; omega
        rw [getElem_prefixUpTo (by omega : (T.prefixUpTo (r + 1)).verts.length - 1 ≤ r + 1)
          (hk := hr1)]
        congr 1
      rw [h0, h1, hget.1, hget.2]
      exact hnot_D
  · have hrev' : L.revDigraph.Adj T.terVert P.verts[j] := hter ▸ hback_rev
    have hfresh : (T.terVert, P.verts[j]) ∉ T.arcSet := hter ▸ harcT
    have halm : AlmostAltTrail L (T.snoc P.verts[j]) := by
      refine ⟨hT.1.snoc hrev' hfresh, by simpa using hT.2.1, ?_, ?_, ?_⟩
      · intro i m hi hm him heq
        have hi_len : i < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hi
        have hm_len : m + 1 < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hm
        have hiT : i < T.verts.length := by omega
        have hmT : m < T.verts.length := by omega
        rw [getElem_snoc_left hiT, getElem_snoc_left hmT] at heq
        have hmem : T.verts[i] ∈ trailVertSet L.P := by
          by_cases hm_last : m = T.verts.length - 1
          · subst hm_last
            rw [← Trail.terVert_eq_getLast_idx] at heq
            rw [heq]
            exact hT.2.2.2.1 i (by omega) heq
          · exact hT.2.2.1 i m hiT (by omega) him heq
        rw [getElem_snoc_left hiT]
        exact hmem
      · intro i hi heq
        have hi_len : i + 1 < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hi
        have hiT : i < T.verts.length := by omega
        rw [Trail.terVert_snoc] at heq ⊢
        rw [getElem_snoc_left hiT] at heq
        exact mem_trailVertSet_iff.mpr
          ⟨P, hP, Trail.mem_vertSet_iff.mpr (List.getElem_mem (by omega))⟩
      · intro i hi0 hi' hvP hfwd
        have hi_len : i + 1 < T.verts.length + 1 := by simpa [Trail.verts_snoc] using hi'
        by_cases hi_last : i = T.verts.length - 1
        · subst hi_last
          have hlen : T.verts.length - 1 < T.verts.length :=
            Nat.sub_lt T.verts_pos_length Nat.one_pos
          have hidx : T.verts.length - 1 + 1 = T.verts.length := by
            have := T.verts_pos_length; omega
          rw [getElem_snoc_left hlen, ← Trail.terVert_eq_getLast_idx]
          have hget_last : (T.snoc P.verts[j]).verts[T.verts.length - 1 + 1] = P.verts[j] := by
            simp [Trail.verts_snoc, hidx]
          rw [hget_last, hter]
          exact (L.revDigraph_backward_iff P.verts[j + 1] P.verts[j]).mpr harcP
        · exact goBackCond_snoc_lt hT.2.2.2.2 hi0
            (by have := T.verts_pos_length; omega) hvP hfwd
    have hlen : (T.snoc P.verts[j]).verts.length = T.verts.length + 1 := by
      simp [Trail.verts_snoc]
    refine ⟨T.snoc P.verts[j], halm, by simp, fun _ ↦ ⟨by rw [hlen]; exact T.verts_pos_length, ?_⟩⟩
    have h0 : (T.snoc P.verts[j]).verts[(T.snoc P.verts[j]).verts.length - 1 - 1] = T.terVert := by
      have hlen_lt : T.verts.length - 1 < T.verts.length :=
        Nat.sub_lt T.verts_pos_length Nat.one_pos
      have hidx0 : (T.snoc P.verts[j]).verts.length - 1 - 1 = T.verts.length - 1 := by
        rw [hlen]; omega
      rw [getElem_snoc_left (by omega : (T.snoc P.verts[j]).verts.length - 1 - 1 < T.verts.length)]
      rw [Trail.terVert_eq_getLast_idx]
      congr 1
    have h1 : (T.snoc P.verts[j]).verts[(T.snoc P.verts[j]).verts.length - 1] = P.verts[j] := by
      have hidx1 : (T.snoc P.verts[j]).verts.length - 1 = T.verts.length := by rw [hlen]; omega
      simp [Trail.verts_snoc]
    rw [h0, h1, hter]
    exact hnot_D

private lemma canExitForward_lt_lastReachIdx {L : PartiallyLinkedWeb V} {P : Trail V} (hP : P ∈ L.P)
    {j : ℕ} (hj : j < lastReachIdx L P) :
    CanExitForward L (P.verts[j]'(hj.trans (lastReachIdx_lt L P))) := by
  set k := lastReachIdx L P
  have hk_pos : 0 < k := by omega
  have hspec := lastReachIdx_spec L P
  have hk_reach : ∃ T : Trail V,
      AlmostAltTrail L T ∧ T.terVert = P.verts[k]'(lastReachIdx_lt L P) := by
    rcases hspec with h0 | ⟨T, hT, hter⟩
    · exact (Nat.ne_of_gt hk_pos h0).elim
    · exact ⟨T, hT.almostAltTrail, hter⟩
  have hdown : ∀ d : ℕ, d ≤ k → 0 < k - d →
      CanExitForward L (P.verts[k - 1 - d]'(by have := lastReachIdx_lt L P; omega)) := by
    intro d
    induction d with
    | zero =>
      intro _ _
      have hj_lt : (k - 1) + 1 < P.verts.length := by
        have := lastReachIdx_lt L P; omega
      have hk_eq : k - 1 + 1 = k := by omega
      have hreach' : ∃ T : Trail V, AlmostAltTrail L T ∧ T.terVert = P.verts[k - 1 + 1] := by
        simpa [hk_eq] using hk_reach
      exact canExitForward_backward_step hP hj_lt hreach'
    | succ d ih =>
      intro hd hpos
      obtain ⟨T, hT, hter, _⟩ := ih (by omega) (by omega)
      have hj_lt : (k - 1 - (d + 1)) + 1 < P.verts.length := by
        have := lastReachIdx_lt L P; omega
      have heq : k - 1 - (d + 1) + 1 = k - 1 - d := by omega
      exact canExitForward_backward_step hP hj_lt ⟨T, hT, by simpa [heq] using hter⟩
  have hres := hdown (k - 1 - j) (by omega) (by omega)
  have heq : k - 1 - (k - 1 - j) = j := by omega
  simpa [heq] using hres

/-- If `L.hatA.Nonempty` and `L` admits no augmenting trail, then `L.toWeb` is hindered
(`arXiv:2410.19583v2`, Section 3.1, `lem: no aug hind`). -/
theorem isHindered_of_no_augmentingTrail (L : PartiallyLinkedWeb V) (hne : L.hatA.Nonempty)
    (hno : ¬ ∃ T : Trail V, IsAugmentingTrail L T) :
    IsHindered L.toWeb := by
  let S : Set V := {v : V | ∃ P ∈ L.P, v = P.verts[lastReachIdx L P]'(lastReachIdx_lt L P)}
  let ℋ : Set (Trail V) := {H : Trail V | ∃ P ∈ L.P, H = P.prefixUpTo (lastReachIdx L P)}
  have hsep : IsSeparator L.D L.A L.B S := by
    intro Q hQ
    by_contra havoid
    rw [Set.not_nonempty_iff_eq_empty] at havoid
    have hQ_notS : ∀ v ∈ Q.vertSet, v ∉ S := fun v hvQ hvS ↦ by
      have : v ∈ Q.vertSet ∩ S := ⟨hvQ, hvS⟩
      rw [havoid] at this
      exact this
    have hQ_xy := isXYPath_iff.mp hQ
    have hQ_can : ∀ (m : ℕ) (hm : m < Q.verts.length), CanExitForward L Q.verts[m] := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hq0A : Q.verts[0] ∈ L.A := by
          simpa [Trail.inVert_eq_verts_zero] using hQ_xy.2.1
        by_cases hq0_in : Q.verts[0] ∈ inSet L.P
        · rcases mem_inSet_iff.mp hq0_in with ⟨P, hP, hPin⟩
          have hP0 : P.verts[0]'(P.verts_pos_length) = Q.verts[0] := by
            simpa [Trail.inVert_eq_verts_zero] using hPin
          have hk_pos : 0 < lastReachIdx L P := by
            by_contra h0
            have h0eq : lastReachIdx L P = 0 := by omega
            apply hQ_notS Q.verts[0] (Trail.mem_vertSet_iff.mpr (List.getElem_mem hm))
            refine ⟨P, hP, ?_⟩
            rw [← hP0]
            congr 1; exact h0eq.symm
          exact hP0 ▸ canExitForward_lt_lastReachIdx hP hk_pos
        · have hq0_hatA : Q.verts[0] ∈ L.hatA := ⟨hq0A, hq0_in⟩
          have htriv : IsAlternatingTrail L (Trail.trivial Q.verts[0]) :=
            isAlternatingTrail_trivial_iff.mpr hq0_hatA
          exact ⟨Trail.trivial Q.verts[0], htriv.almostAltTrail, rfl, fun hP ↦
            (Set.disjoint_left.mp L.disjoint_hatA_trailVertSet hq0_hatA hP).elim⟩
      | succ m ih =>
        intro hm
        have hm_prev : m < Q.verts.length := by omega
        have hcan_m := ih hm_prev
        have hadj : L.D.Adj Q.verts[m] Q.verts[m + 1] :=
          List.isChain_iff_getElem.mp hQ_xy.1.1.1 m hm
        by_cases harcP : (Q.verts[m], Q.verts[m + 1]) ∈ trailArcSet L.P
        · rcases mem_trailArcSet_iff.mp harcP with ⟨P, hP, he⟩
          rw [Trail.mem_arcSet_iff, Trail.arcList_def] at he
          obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
          rw [List.length_zip, List.length_tail] at hj
          have hj1 : j + 1 < P.verts.length := by omega
          have hget : P.verts[j] = Q.verts[m] ∧ P.verts[j + 1] = Q.verts[m + 1] := by
            have hzip : (P.verts.zip P.verts.tail)[j] =
                (P.verts[j]'(by omega), P.verts.tail[j]'(by rw [List.length_tail]; omega)) :=
              List.getElem_zip
            rw [hzip, List.getElem_tail] at hje
            exact Prod.ext_iff.mp hje
          obtain ⟨T, hT, hter⟩ := canExitForward_implies_altReach hcan_m
          have hj_le : j ≤ lastReachIdx L P :=
            le_lastReachIdx_of_altReach L P (by omega) ⟨T, hT, hter.trans hget.1.symm⟩
          have hj_ne : j ≠ lastReachIdx L P := by
            intro hjeq
            apply hQ_notS Q.verts[m] (Trail.mem_vertSet_iff.mpr (List.getElem_mem hm_prev))
            refine ⟨P, hP, ?_⟩
            rw [← hget.1]
            congr 1
          have hj1_le : j + 1 ≤ lastReachIdx L P := by omega
          have hj1_ne : j + 1 ≠ lastReachIdx L P := by
            intro hjeq
            apply hQ_notS Q.verts[m + 1] (Trail.mem_vertSet_iff.mpr (List.getElem_mem hm))
            refine ⟨P, hP, ?_⟩
            rw [← hget.2]
            congr 1
          exact hget.2 ▸ canExitForward_lt_lastReachIdx hP (by omega)
        · obtain ⟨T, hT, hter⟩ := altReach_step_forward hcan_m hadj harcP
          by_cases hmemP : Q.verts[m + 1] ∈ trailVertSet L.P
          · rcases mem_trailVertSet_iff.mp hmemP with ⟨P, hP, hvP⟩
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hvP
            have hj_le : j ≤ lastReachIdx L P :=
              le_lastReachIdx_of_altReach L P hj ⟨T, hT, hter.trans hjeq.symm⟩
            have hj_ne : j ≠ lastReachIdx L P := by
              intro hjeq'
              apply hQ_notS Q.verts[m + 1] (Trail.mem_vertSet_iff.mpr (List.getElem_mem hm))
              refine ⟨P, hP, ?_⟩
              rw [← hjeq]
              congr 1
            exact hjeq ▸ canExitForward_lt_lastReachIdx hP (by omega)
          · exact ⟨T, hT.almostAltTrail, hter, fun h' ↦ (hmemP h').elim⟩
    have hlast_lt : Q.verts.length - 1 < Q.verts.length :=
      Nat.sub_lt Q.verts_pos_length Nat.one_pos
    obtain ⟨T, hT, hter⟩ := canExitForward_implies_altReach (hQ_can (Q.verts.length - 1) hlast_lt)
    rw [← Trail.terVert_eq_getLast_idx] at hter
    have hterB : Q.terVert ∈ L.B := hQ_xy.2.2.1
    have hter_not_terP : Q.terVert ∉ terSet L.P := by
      intro hmem
      rcases mem_terSet_iff.mp hmem with ⟨P, hP, hPter⟩
      have hPlast : P.verts[P.verts.length - 1]'(Nat.sub_lt P.verts_pos_length Nat.one_pos) =
          Q.terVert := by
        simpa [Trail.terVert_eq_getLast_idx] using hPter
      have hle : P.verts.length - 1 ≤ lastReachIdx L P :=
        le_lastReachIdx_of_altReach L P (Nat.sub_lt P.verts_pos_length Nat.one_pos)
          ⟨T, hT, hter.trans hPlast.symm⟩
      have hlt : lastReachIdx L P < P.verts.length := lastReachIdx_lt L P
      have heq : lastReachIdx L P = P.verts.length - 1 := by omega
      apply hQ_notS Q.terVert (Q.terVert_mem_vertSet)
      refine ⟨P, hP, ?_⟩
      rw [← hPlast]
      congr 1; exact heq.symm
    exact hno ⟨T, hT, hter.symm ▸ ⟨hterB, hter_not_terP⟩⟩
  refine ⟨ℋ, S, hsep, ?_, ?_, ?_, ?_⟩
  · rintro H ⟨P, hP, rfl⟩
    have hP_xy := isXYPath_iff.mp (L.isPartialLinkage.1 P hP)
    set k := lastReachIdx L P
    have hk_lt : k < P.verts.length := lastReachIdx_lt L P
    refine isXYPath_iff.mpr ⟨hP_xy.1.prefixUpTo k, by simpa using hP_xy.2.1,
      ⟨P, hP, Trail.terVert_prefixUpTo P hk_lt⟩, fun x hx ↦ ?_⟩
    rcases (P.prefixUpTo k).mem_interiorVerts_iff.mp hx with ⟨i, hi0, hi_last, hix⟩
    have hlen : (P.prefixUpTo k).verts.length = k + 1 := by
      rw [Trail.verts_prefixUpTo, List.length_take]; omega
    rw [hlen] at hi_last
    have hi_k : i < k := by omega
    have hi_P : i < P.verts.length := hi_k.trans hk_lt
    have hx_eq : P.verts[i] = x := by
      have hg : (P.prefixUpTo k).verts[i] = P.verts[i] := by
        simp [Trail.verts_prefixUpTo, List.getElem_take]
      rw [← hg, hix]
    rintro (hxA | hxS)
    · have hmem_int : x ∈ P.interiorVerts := by
        refine P.mem_interiorVerts_iff.mpr ⟨i, hi0, ?_, hx_eq⟩
        omega
      exact hP_xy.2.2.2 x hmem_int (Or.inl hxA)
    · rcases hxS with ⟨P', hP', hxP'⟩
      have hdisj : P' = P := by
        by_contra hne
        exact (Set.disjoint_left.mp (L.isPartialLinkage.2 hP' hP hne)
          (hxP' ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem _)))
          (Trail.mem_vertSet_iff.mpr (hx_eq ▸ List.getElem_mem hi_P))
      subst hdisj
      have heq_idx : i = k := by
        rw [← hx_eq] at hxP'
        have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
        have hfin : (⟨i, hi_P⟩ : Fin P'.verts.length) = ⟨k, hk_lt⟩ :=
          hinj (show P'.verts[(⟨i, hi_P⟩ : Fin P'.verts.length)] =
              P'.verts[(⟨k, hk_lt⟩ : Fin P'.verts.length)] from hxP')
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        exact hval
      omega
  · rintro H₁ ⟨P₁, hP₁, rfl⟩ H₂ ⟨P₂, hP₂, rfl⟩ hne
    have hPne : P₁ ≠ P₂ := by
      rintro rfl
      exact hne rfl
    exact (L.isPartialLinkage.2 hP₁ hP₂ hPne).mono
      (Trail.vertSet_prefixUpTo_subset _ _) (Trail.vertSet_prefixUpTo_subset _ _)
  · have hin_eq : inSet ℋ = inSet L.P := by
      ext v
      simp only [ℋ, mem_inSet_iff]
      constructor
      · rintro ⟨H, ⟨P, hP, rfl⟩, rfl⟩
        exact ⟨P, hP, P.inVert_prefixUpTo (lastReachIdx L P)⟩
      · rintro ⟨P, hP, rfl⟩
        exact ⟨P.prefixUpTo (lastReachIdx L P), ⟨P, hP, rfl⟩,
          P.inVert_prefixUpTo (lastReachIdx L P)⟩
    rw [hin_eq]
    refine ⟨fun v ⟨P, hP, hv⟩ ↦ ?_, fun hsub ↦ ?_⟩
    · exact hv ▸ (isXYPath_iff.mp (L.isPartialLinkage.1 P hP)).2.1
    · obtain ⟨a, haA, ha_not⟩ := hne
      exact ha_not (hsub haA)
  · ext v
    simp only [ℋ, S, mem_terSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨H, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨P, hP, Trail.terVert_prefixUpTo P (lastReachIdx_lt L P)⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P.prefixUpTo (lastReachIdx L P), ⟨P, hP, rfl⟩,
        Trail.terVert_prefixUpTo P (lastReachIdx_lt L P)⟩

end Lemma3_2

/-! ### 3. Strongly Disjoint Augmentation (`exists_partialLinkage_augmenting`) -/

section Lemma3_3

variable {V : Type u}

private def trailOfArrowWalk {Q : V → V → Type*} {s t : V} (p : TauCeti.ArrowWalk Q s t) :
    Trail V :=
  Trail.ofList p.vertices (@Quiver.Path.vertices_ne_nil V ⟨Q⟩ s t p)

private lemma verts_trailOfArrowWalk {Q : V → V → Type*} {s t : V} (p : TauCeti.ArrowWalk Q s t) :
    (trailOfArrowWalk p).verts = p.vertices :=
  Trail.verts_ofList p.vertices (@Quiver.Path.vertices_ne_nil V ⟨Q⟩ s t p)

private lemma trailOfArrowWalk_isXYPath {D : Digraph V} {A B : Set V} {s t : V}
    (hnoA : ∀ v ∈ A, ∀ u : V, ¬ D.Adj u v) (hnoB : ∀ v ∈ B, ∀ w : V, ¬ D.Adj v w)
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : p.IsPath) (hs : s ∈ A) (ht : t ∈ B) :
    IsXYPath D A B (trailOfArrowWalk p) := by
  have hv : (trailOfArrowWalk p).verts = p.vertices := verts_trailOfArrowWalk p
  have hchain := p.isChain_vertices
  have hnodup : (trailOfArrowWalk p).verts.Nodup := by
    rw [hv]; exact (TauCeti.ArrowWalk.isPath_def _).mp hp
  refine isXYPath_iff.mpr ⟨⟨⟨?_, ?_⟩, hnodup⟩, ?_, ?_, fun v hv_int ↦ ?_⟩
  · rw [hv]
    exact hchain.imp fun {a b} ⟨e⟩ ↦ e.down
  · rw [Trail.arcList_def]
    refine List.Nodup.of_map Prod.fst ?_
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have hi : i.1 < ((trailOfArrowWalk p).verts.zip (trailOfArrowWalk p).verts.tail).length := by
      simpa using i.2
    have hj : j.1 < ((trailOfArrowWalk p).verts.zip (trailOfArrowWalk p).verts.tail).length := by
      simpa using j.2
    have hli : i.1 < (trailOfArrowWalk p).verts.length := by
      simp only [List.length_zip, List.length_tail] at hi; omega
    have hlj : j.1 < (trailOfArrowWalk p).verts.length := by
      simp only [List.length_zip, List.length_tail] at hj; omega
    simp only [List.getElem_map, List.getElem_zip] at heq
    have hfin : (⟨i.1, hli⟩ : Fin (trailOfArrowWalk p).verts.length) = ⟨j.1, hlj⟩ :=
      List.nodup_iff_injective_getElem.mp hnodup
        (show (trailOfArrowWalk p).verts[(⟨i.1, hli⟩ : Fin (trailOfArrowWalk p).verts.length)] =
            (trailOfArrowWalk p).verts[(⟨j.1, hlj⟩ : Fin (trailOfArrowWalk p).verts.length)] from
          heq)
    have hval : (⟨i.1, hli⟩ : Fin (trailOfArrowWalk p).verts.length).1 =
        (⟨j.1, hlj⟩ : Fin (trailOfArrowWalk p).verts.length).1 := congrArg Fin.val hfin
    exact Fin.ext hval
  · have hh : (trailOfArrowWalk p).verts.head? = some s := by
      rw [hv]; exact @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ s t p
    have hhd : (trailOfArrowWalk p).verts.head? = some (trailOfArrowWalk p).inVert := by
      rw [Trail.inVert_eq_head, List.head?_eq_some_head]
    have heq : (trailOfArrowWalk p).inVert = s := Option.some.inj (hhd.symm.trans hh)
    rw [heq]; exact hs
  · have hl : (trailOfArrowWalk p).verts.getLast? = some t := by
      rw [hv]; exact p.vertices_getLast?
    have hgl : (trailOfArrowWalk p).verts.getLast? = some (trailOfArrowWalk p).terVert := by
      rw [Trail.terVert_def, List.getLast?_eq_some_getLast]
    have heq : (trailOfArrowWalk p).terVert = t := Option.some.inj (hgl.symm.trans hl)
    rw [heq]; exact ht
  · rcases (trailOfArrowWalk p).mem_interiorVerts_iff.mp hv_int with ⟨i, hi0, hi_last, hiv⟩
    have hchain' : (trailOfArrowWalk p).verts.IsChain D.Adj := by
      rw [hv]; exact hchain.imp fun {a b} ⟨e⟩ ↦ e.down
    have hadj_in : D.Adj (trailOfArrowWalk p).verts[i - 1] (trailOfArrowWalk p).verts[i] := by
      have hch := List.isChain_iff_getElem.mp hchain' (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      simp only [hidx] at hch
      exact hch
    have hadj_out : D.Adj (trailOfArrowWalk p).verts[i] (trailOfArrowWalk p).verts[i + 1] :=
      List.isChain_iff_getElem.mp hchain' i hi_last
    rw [← hiv]
    rintro (hvA | hvB)
    · exact hnoA _ hvA _ hadj_in
    · exact hnoB _ hvB _ hadj_out

private lemma single_trail_augmenting_local (L : PartiallyLinkedWeb V) {T : Trail V}
    (hT : IsAugmentingTrail L T) :
    ∃ 𝒬 : Set (Trail V),
      (∀ Q ∈ 𝒬, IsXYPath L.D L.A L.B Q) ∧
      AreDisjoint 𝒬 ∧
      trailVertSet 𝒬 ⊆ trailVertSet (pathsMeeting L T) ∪ T.vertSet ∧
      inSet 𝒬 = insert T.inVert (inSet (pathsMeeting L T)) ∧
      terSet 𝒬 = insert T.terVert (terSet (pathsMeeting L T)) := by
  classical
  let 𝒫T := pathsMeeting L T
  let C : Set V := trailVertSet 𝒫T ∪ T.vertSet
  have h𝒫T_fin : 𝒫T.Finite := finite_pathsMeeting L T
  have hC_fin : C.Finite := (h𝒫T_fin.biUnion fun P _ ↦ finite_vertSet P).union (finite_vertSet T)
  let _hfinC : Finite C := hC_fin.to_subtype
  let AC : Finset C :=
    (hC_fin.toFinset.attach.filter (fun x ↦ x.1 ∈ insert T.inVert (inSet 𝒫T))).map
      ⟨fun x ↦ ⟨x.1, hC_fin.mem_toFinset.mp x.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _)⟩
  let BC : Finset C :=
    (hC_fin.toFinset.attach.filter (fun x ↦ x.1 ∈ insert T.terVert (terSet 𝒫T))).map
      ⟨fun x ↦ ⟨x.1, hC_fin.mem_toFinset.mp x.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _)⟩
  have hAC_mem : ∀ x : C, x ∈ AC ↔ x.1 ∈ insert T.inVert (inSet 𝒫T) := by
    intro x
    simp only [AC, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hvC, hvA, hveq⟩
      exact (congrArg Subtype.val hveq) ▸ hvA
    · intro hxA
      exact ⟨x.1, hC_fin.mem_toFinset.mpr x.2, hxA, rfl⟩
  have hBC_mem : ∀ x : C, x ∈ BC ↔ x.1 ∈ insert T.terVert (terSet 𝒫T) := by
    intro x
    simp only [BC, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hvC, hvB, hveq⟩
      exact (congrArg Subtype.val hveq) ▸ hvB
    · intro hxB
      exact ⟨x.1, hC_fin.mem_toFinset.mpr x.2, hxB, rfl⟩
  let Qrel : C → C → Type := fun x y ↦
    PLift (L.D.Adj x.1 y.1 ∧ ((x.1, y.1) ∈ T.arcSet ∨ (x.1, y.1) ∈ trailArcSet 𝒫T))
  have hmem_C_of_P : ∀ {P : Trail V}, P ∈ 𝒫T → ∀ {v : V}, v ∈ P.vertSet → v ∈ C :=
    fun {P} hP {v} hv ↦ Or.inl (mem_trailVertSet_iff.mpr ⟨P, hP, hv⟩)
  have hmem_C_of_T : ∀ {v : V}, v ∈ T.vertSet → v ∈ C := fun hv ↦ Or.inr hv
  have hAC_card : AC.card = h𝒫T_fin.toFinset.card + 1 := by
    let f : h𝒫T_fin.toFinset → C := fun P ↦
      ⟨P.1.inVert, hmem_C_of_P (h𝒫T_fin.mem_toFinset.mp P.2) P.1.inVert_mem_vertSet⟩
    have hf_inj : Function.Injective f := by
      intro P₁ P₂ h
      have hin : P₁.1.inVert = P₂.1.inVert := congrArg Subtype.val h
      have hP₁ : P₁.1 ∈ L.P := (h𝒫T_fin.mem_toFinset.mp P₁.2).1
      have hP₂ : P₂.1 ∈ L.P := (h𝒫T_fin.mem_toFinset.mp P₂.2).1
      by_contra hne
      have hne' : P₁.1 ≠ P₂.1 := fun heq ↦ hne (Subtype.ext heq)
      exact (Set.disjoint_left.mp (L.isPartialLinkage.2 hP₁ hP₂ hne')
        P₁.1.inVert_mem_vertSet) (hin ▸ P₂.1.inVert_mem_vertSet)
    let inC : C := ⟨T.inVert, hmem_C_of_T T.inVert_mem_vertSet⟩
    have hinC_not : inC ∉ Finset.univ.image f := by
      rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨P, _, hPe⟩
      have hP_mem : P.1 ∈ L.P := (h𝒫T_fin.mem_toFinset.mp P.2).1
      have hTin : T.inVert ∈ inSet L.P := ⟨P.1, hP_mem, congrArg Subtype.val hPe⟩
      exact hT.1.inVert_mem_hatA.2 hTin
    have hAC_eq : AC = insert inC (Finset.univ.image f) := by
      ext x
      rw [hAC_mem, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (hx | hx)
        · exact Or.inl (Subtype.ext hx)
        · rcases mem_inSet_iff.mp hx with ⟨P, hP, hPin⟩
          exact Or.inr ⟨⟨P, h𝒫T_fin.mem_toFinset.mpr hP⟩, Finset.mem_univ _, Subtype.ext hPin⟩
      · rintro (rfl | ⟨P, _, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (mem_inSet_iff.mpr ⟨P.1, h𝒫T_fin.mem_toFinset.mp P.2, rfl⟩)
    rw [hAC_eq, Finset.card_insert_of_notMem hinC_not, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_coe]
  have hBC_card : BC.card = h𝒫T_fin.toFinset.card + 1 := by
    let f : h𝒫T_fin.toFinset → C := fun P ↦
      ⟨P.1.terVert, hmem_C_of_P (h𝒫T_fin.mem_toFinset.mp P.2) P.1.terVert_mem_vertSet⟩
    have hf_inj : Function.Injective f := by
      intro P₁ P₂ h
      have hter : P₁.1.terVert = P₂.1.terVert := congrArg Subtype.val h
      have hP₁ : P₁.1 ∈ L.P := (h𝒫T_fin.mem_toFinset.mp P₁.2).1
      have hP₂ : P₂.1 ∈ L.P := (h𝒫T_fin.mem_toFinset.mp P₂.2).1
      by_contra hne
      have hne' : P₁.1 ≠ P₂.1 := fun heq ↦ hne (Subtype.ext heq)
      exact (Set.disjoint_left.mp (L.isPartialLinkage.2 hP₁ hP₂ hne')
        P₁.1.terVert_mem_vertSet) (hter ▸ P₂.1.terVert_mem_vertSet)
    let terC : C := ⟨T.terVert, hmem_C_of_T T.terVert_mem_vertSet⟩
    have hterC_not : terC ∉ Finset.univ.image f := by
      rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨P, _, hPe⟩
      have hP_mem : P.1 ∈ L.P := (h𝒫T_fin.mem_toFinset.mp P.2).1
      have hTter : T.terVert ∈ terSet L.P := ⟨P.1, hP_mem, congrArg Subtype.val hPe⟩
      exact hT.2.2 hTter
    have hBC_eq : BC = insert terC (Finset.univ.image f) := by
      ext x
      rw [hBC_mem, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (hx | hx)
        · exact Or.inl (Subtype.ext hx)
        · rcases mem_terSet_iff.mp hx with ⟨P, hP, hPter⟩
          exact Or.inr ⟨⟨P, h𝒫T_fin.mem_toFinset.mpr hP⟩, Finset.mem_univ _, Subtype.ext hPter⟩
      · rintro (rfl | ⟨P, _, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (mem_terSet_iff.mpr ⟨P.1, h𝒫T_fin.mem_toFinset.mp P.2, rfl⟩)
    rw [hBC_eq, Finset.card_insert_of_notMem hterC_not, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_coe]
  let _quivC : Quiver C := ⟨Qrel⟩
  obtain ⟨m, a, b, Qw, X, ha, hb, hQw_path, _, hdisjQw, hX_sep, hmX⟩ :=
    TauCeti.exists_paths_setSeparator_card_eq (Q := Qrel) AC BC
  have hm_ge : h𝒫T_fin.toFinset.card + 1 ≤ m := by
    rw [← hmX]
    by_contra hlt
    have hle : X.card ≤ h𝒫T_fin.toFinset.card := by omega
    have hwalk_of_P : ∀ P : Trail V, (hP : P ∈ 𝒫T) → ∀ (i j : ℕ),
        ∀ hij : i ≤ j, ∀ hj : j < P.verts.length,
        ∃ w : TauCeti.ArrowWalk Qrel
          ⟨P.verts[i]'(hij.trans_lt hj),
            hmem_C_of_P hP (Trail.mem_vertSet_iff.mpr (List.getElem_mem (hij.trans_lt hj)))⟩
          ⟨P.verts[j]'hj,
            hmem_C_of_P hP (Trail.mem_vertSet_iff.mpr (List.getElem_mem hj))⟩,
          ∀ v ∈ w.vertices,
            ∃ r, i ≤ r ∧ r ≤ j ∧ ∃ hr : r < P.verts.length, v.1 = P.verts[r] := by
      intro P hP i j hij hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero =>
        refine ⟨TauCeti.ArrowWalk.nil _, fun v hv ↦ ?_⟩
        simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv
        exact ⟨i, le_refl _, le_refl _, hj, congrArg Subtype.val hv⟩
      | succ d ih =>
        obtain ⟨w, hw⟩ := ih (Nat.le_add_right _ _) (by omega)
        have hP_xy := isXYPath_iff.mp (L.isPartialLinkage.1 P hP.1)
        have hadj : L.D.Adj P.verts[i + d] P.verts[i + d + 1] :=
          List.isChain_iff_getElem.mp hP_xy.1.1.1 (i + d) hj
        have harc : (P.verts[i + d], P.verts[i + d + 1]) ∈ trailArcSet 𝒫T := by
          refine mem_trailArcSet_iff.mpr ⟨P, hP, ?_⟩
          rw [Trail.mem_arcSet_iff, Trail.arcList_def]
          have hlen : i + d < (P.verts.zip P.verts.tail).length := by
            rw [List.length_zip, List.length_tail]; omega
          have hzip : (P.verts.zip P.verts.tail)[i + d] =
              (P.verts[i + d], P.verts[i + d + 1]) := by
            rw [List.getElem_zip, List.getElem_tail]
          exact hzip ▸ List.getElem_mem hlen
        refine ⟨w.cons ⟨⟨hadj, Or.inr harc⟩⟩, fun v hv ↦ ?_⟩
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hv
        rcases hv with hv | rfl
        · obtain ⟨r, hir, hrj, hr, hvr⟩ := hw v hv
          exact ⟨r, hir, by omega, hr, hvr⟩
        · exact ⟨i + (d + 1), by omega, le_refl _, hj, rfl⟩
    have hX_meets_P : ∀ P ∈ 𝒫T, ∃ x ∈ X, x.1 ∈ P.vertSet := by
      intro P hP
      by_contra hnone
      push Not at hnone
      have h0 : 0 < P.verts.length := P.verts_pos_length
      have hlast : P.verts.length - 1 < P.verts.length := Nat.sub_lt h0 Nat.one_pos
      obtain ⟨w, hw⟩ := hwalk_of_P P hP 0 (P.verts.length - 1) (Nat.zero_le _) hlast
      have havoid : ∀ v ∈ w.vertices, v ∉ (X : Set C) := fun v hv hvX ↦ by
        obtain ⟨r, _, _, hr, hvr⟩ := hw v hv
        exact hnone v hvX (hvr ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem hr))
      have ha0 : ⟨P.verts[0], hmem_C_of_P hP (Trail.mem_vertSet_iff.mpr (List.getElem_mem h0))⟩ ∈
          AC := (hAC_mem _).mpr (Or.inr (mem_inSet_iff.mpr ⟨P, hP, Trail.inVert_eq_verts_zero P⟩))
      have hb0 : ⟨P.verts[P.verts.length - 1],
          hmem_C_of_P hP (Trail.mem_vertSet_iff.mpr (List.getElem_mem hlast))⟩ ∈ BC :=
        (hBC_mem _).mpr (Or.inr (mem_terSet_iff.mpr ⟨P, hP, (Trail.terVert_eq_getLast_idx P)⟩))
      exact hX_sep _ ha0 _ hb0 (TauCeti.reachableAvoiding_def.mpr ⟨w, havoid⟩)
    choose xP hxPX hxPP using fun P : h𝒫T_fin.toFinset ↦
      hX_meets_P P.1 (h𝒫T_fin.mem_toFinset.mp P.2)
    have hxP_inj : Function.Injective xP := fun P₁ P₂ heq ↦ by
      by_contra hne
      have hdisj := L.isPartialLinkage.2 (h𝒫T_fin.mem_toFinset.mp P₁.2).1
        (h𝒫T_fin.mem_toFinset.mp P₂.2).1 (fun h ↦ hne (Subtype.ext h))
      exact Set.disjoint_left.mp hdisj (hxPP P₁) (heq ▸ hxPP P₂)
    have hsub_X : Finset.univ.image xP ⊆ X := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨P, _, rfl⟩; exact hxPX P
    have hcard_eq : (Finset.univ.image xP).card = h𝒫T_fin.toFinset.card := by
      rw [Finset.card_image_of_injective _ hxP_inj, Finset.card_univ, Fintype.card_coe]
    have hX_eq_image : Finset.univ.image xP = X :=
      Finset.eq_of_subset_of_card_le hsub_X (by omega)
    have hx_unique_on_P : ∀ P : h𝒫T_fin.toFinset, ∀ x ∈ X, x.1 ∈ P.1.vertSet → x = xP P := by
      intro P x hxX hxP
      rw [← hX_eq_image, Finset.mem_image] at hxX
      obtain ⟨P', _, rfl⟩ := hxX
      by_cases hPP' : P' = P
      · subst hPP'; rfl
      · exfalso
        have hdisj := L.isPartialLinkage.2 (h𝒫T_fin.mem_toFinset.mp P'.2).1
          (h𝒫T_fin.mem_toFinset.mp P.2).1 (fun h ↦ hPP' (Subtype.ext h))
        exact Set.disjoint_left.mp hdisj (hxPP P') hxP
    let R_A : Set C := {v : C | ∃ a0 ∈ AC, TauCeti.ReachableAvoiding Qrel (X : Set C) a0 v}
    have hP_idx_prop : ∀ P : h𝒫T_fin.toFinset, ∃ kP : ℕ, ∃ hkP : kP < P.1.verts.length,
        (xP P).1 = P.1.verts[kP] ∧
        (∀ j : ℕ, j < kP → ∃ hj : j < P.1.verts.length,
          (⟨P.1.verts[j]'hj, hmem_C_of_P (h𝒫T_fin.mem_toFinset.mp P.2)
            (Trail.mem_vertSet_iff.mpr (List.getElem_mem hj))⟩ : C) ∈ R_A) ∧
        (∀ j : ℕ, kP < j → ∀ hj : j < P.1.verts.length,
          (⟨P.1.verts[j]'hj, hmem_C_of_P (h𝒫T_fin.mem_toFinset.mp P.2)
            (Trail.mem_vertSet_iff.mpr (List.getElem_mem hj))⟩ : C) ∉ R_A) := by
      intro P
      obtain ⟨kP, hkP, hkx⟩ := List.mem_iff_getElem.mp (Trail.mem_vertSet_iff.mp (hxPP P))
      have hP_xy := isXYPath_iff.mp (L.isPartialLinkage.1 P.1 (h𝒫T_fin.mem_toFinset.mp P.2).1)
      have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
      refine ⟨kP, hkP, hkx.symm, ?_, ?_⟩
      · intro j hj_lt
        have hj : j < P.1.verts.length := hj_lt.trans hkP
        obtain ⟨w, hw⟩ := hwalk_of_P P.1 (h𝒫T_fin.mem_toFinset.mp P.2) 0 j (Nat.zero_le _) hj
        have havoid : ∀ v ∈ w.vertices, v ∉ (X : Set C) := fun v hv hvX ↦ by
          obtain ⟨r, _, hrj, hr, hvr⟩ := hw v hv
          have hvP : v.1 ∈ P.1.vertSet := hvr ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem hr)
          have hreq : P.1.verts[r] = P.1.verts[kP] := by
            rw [← hvr, hx_unique_on_P P v hvX hvP, hkx]
          have hfin : (⟨r, hr⟩ : Fin P.1.verts.length) = ⟨kP, hkP⟩ := hinj hreq
          have hval := congrArg Fin.val hfin
          dsimp only at hval; omega
        have ha0 : ⟨P.1.verts[0], hmem_C_of_P (h𝒫T_fin.mem_toFinset.mp P.2)
            (Trail.mem_vertSet_iff.mpr (List.getElem_mem P.1.verts_pos_length))⟩ ∈ AC :=
          (hAC_mem _).mpr (Or.inr (mem_inSet_iff.mpr
            ⟨P.1, h𝒫T_fin.mem_toFinset.mp P.2, Trail.inVert_eq_verts_zero P.1⟩))
        exact ⟨hj, _, ha0, TauCeti.reachableAvoiding_def.mpr ⟨w, havoid⟩⟩
      · intro j hkj hj ⟨a0, ha0, hreach⟩
        have hlast : P.1.verts.length - 1 < P.1.verts.length :=
          Nat.sub_lt P.1.verts_pos_length Nat.one_pos
        obtain ⟨w, hw⟩ := hwalk_of_P P.1 (h𝒫T_fin.mem_toFinset.mp P.2) j
          (P.1.verts.length - 1) (by omega) hlast
        have havoid : ∀ v ∈ w.vertices, v ∉ (X : Set C) := fun v hv hvX ↦ by
          obtain ⟨r, hjr, _, hr, hvr⟩ := hw v hv
          have hvP : v.1 ∈ P.1.vertSet := hvr ▸ Trail.mem_vertSet_iff.mpr (List.getElem_mem hr)
          have hreq : P.1.verts[r] = P.1.verts[kP] := by
            rw [← hvr, hx_unique_on_P P v hvX hvP, hkx]
          have hfin : (⟨r, hr⟩ : Fin P.1.verts.length) = ⟨kP, hkP⟩ := hinj hreq
          have hval := congrArg Fin.val hfin
          dsimp only at hval; omega
        have hb0 : ⟨P.1.verts[P.1.verts.length - 1], hmem_C_of_P (h𝒫T_fin.mem_toFinset.mp P.2)
            (Trail.mem_vertSet_iff.mpr (List.getElem_mem hlast))⟩ ∈ BC :=
          (hBC_mem _).mpr (Or.inr (mem_terSet_iff.mpr
            ⟨P.1, h𝒫T_fin.mem_toFinset.mp P.2, Trail.terVert_eq_getLast_idx P.1⟩))
        exact hX_sep _ ha0 _ hb0 (hreach.trans (TauCeti.reachableAvoiding_def.mpr ⟨w, havoid⟩))
    have hT_inv : ∀ n : ℕ, ∀ hn : n < T.verts.length,
        let vn : C := ⟨T.verts[n], hmem_C_of_T (Trail.mem_vertSet_iff.mpr (List.getElem_mem hn))⟩
        vn ∈ R_A ∨ ∃ hn1 : n + 1 < T.verts.length, vn ∈ X ∧
          (⟨T.verts[n + 1], hmem_C_of_T (Trail.mem_vertSet_iff.mpr (List.getElem_mem hn1))⟩ : C) ∈
            R_A := by
      intro n
      induction n with
      | zero =>
        intro hn; left
        have hnotX : (⟨T.verts[0], hmem_C_of_T (Trail.mem_vertSet_iff.mpr (List.getElem_mem hn))⟩ :
            C) ∉ X := by
          intro hxX
          rw [← hX_eq_image, Finset.mem_image] at hxX
          obtain ⟨P, _, hPx⟩ := hxX
          have hT0P : T.verts[0] ∈ P.1.vertSet := by
            simpa [congrArg Subtype.val hPx] using hxPP P
          have hTin : T.verts[0] ∈ trailVertSet L.P :=
            mem_trailVertSet_iff.mpr ⟨P.1, (h𝒫T_fin.mem_toFinset.mp P.2).1, hT0P⟩
          have h0in : T.verts[0] ∈ L.hatA := by
            rw [← Trail.inVert_eq_verts_zero T]; exact hT.1.inVert_mem_hatA
          exact Set.disjoint_left.mp L.disjoint_hatA_trailVertSet h0in hTin
        have ha0 : (⟨T.verts[0], hmem_C_of_T (Trail.mem_vertSet_iff.mpr (List.getElem_mem hn))⟩ :
            C) ∈ AC := (hAC_mem _).mpr (Or.inl (Trail.inVert_eq_verts_zero T))
        exact ⟨_, ha0, TauCeti.ReachableAvoiding.refl hnotX⟩
      | succ n ih =>
        intro hn
        have hn_prev : n < T.verts.length := by omega
        rcases ih hn_prev with hn_RA | ⟨_, _, hn1_RA⟩
        · have hrev : L.revDigraph.Adj T.verts[n] T.verts[n + 1] :=
            List.isChain_iff_getElem.mp hT.1.isTrail.1 n hn
          rcases hrev with ⟨hadj, hnotArcP⟩ | hback_arc
          · let vn1 : C :=
              ⟨T.verts[n + 1], hmem_C_of_T (Trail.mem_vertSet_iff.mpr (List.getElem_mem hn))⟩
            by_cases hvn1X : vn1 ∈ X
            · right
              rw [← hX_eq_image, Finset.mem_image] at hvn1X
              obtain ⟨P, _, hPx⟩ := hvn1X
              have hn1_in_P : T.verts[n + 1] ∈ trailVertSet L.P :=
                mem_trailVertSet_iff.mpr ⟨P.1, (h𝒫T_fin.mem_toFinset.mp P.2).1,
                  by simpa [vn1, congrArg Subtype.val hPx] using hxPP P⟩
              have hn1_not_last : n + 1 < T.verts.length - 1 := by
                by_contra hge
                have hlast : n + 1 = T.verts.length - 1 := by omega
                have hter_eq : T.verts[n + 1] = T.terVert := by
                  rw [Trail.terVert_eq_getLast_idx]; congr 1
                rw [hter_eq] at hn1_in_P
                exact Set.disjoint_left.mp L.disjoint_hatB_trailVertSet ⟨hT.2.1, hT.2.2⟩ hn1_in_P
              have hn2 : n + 2 < T.verts.length := by omega
              have hfwd : L.revDigraph.Adj T.verts[n + 1 - 1] T.verts[n + 1] ∧
                  L.D.Adj T.verts[n + 1 - 1] T.verts[n + 1] := ⟨Or.inl ⟨hadj, hnotArcP⟩, hadj⟩
              have hback := hT.1.goBackCond (n + 1) (by omega) hn2 hn1_in_P hfwd
              have hrev_arc : (T.verts[n + 2], T.verts[n + 1]) ∈ trailArcSet L.P :=
                (L.revDigraph_backward_iff _ _).mp hback
              rcases mem_trailArcSet_iff.mp hrev_arc with ⟨P', hP', harc'⟩
              have hP'eq : P' = P.1 := by
                by_contra hne
                exact Set.disjoint_left.mp (L.isPartialLinkage.2 hP'
                    (h𝒫T_fin.mem_toFinset.mp P.2).1 hne)
                  (Trail.vertSet_of_mem_arcSet harc').2
                  (by simpa [vn1, congrArg Subtype.val hPx] using hxPP P)
              subst hP'eq
              obtain ⟨kP, hkP, hkxP, hkP_lt, _⟩ := hP_idx_prop P
              rw [Trail.mem_arcSet_iff, Trail.arcList_def] at harc'
              obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp harc'
              rw [List.length_zip, List.length_tail] at hj
              have hzip : (P.1.verts.zip P.1.verts.tail)[j] =
                  (P.1.verts[j]'(by omega), P.1.verts.tail[j]'(by rw [List.length_tail]; omega)) :=
                List.getElem_zip
              rw [hzip, List.getElem_tail] at hje
              have hget1 : P.1.verts[j] = T.verts[n + 2] := (Prod.ext_iff.mp hje).1
              have hget2 : P.1.verts[j + 1] = T.verts[n + 1] := (Prod.ext_iff.mp hje).2
              have hP_xy := isXYPath_iff.mp
                (L.isPartialLinkage.1 P.1 (h𝒫T_fin.mem_toFinset.mp P.2).1)
              have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
              have hjk : j + 1 = kP := by
                have hpk : P.1.verts[j + 1]'(by omega) = P.1.verts[kP] := by
                  rw [hget2, ← hkxP]
                  exact (congrArg Subtype.val hPx).symm
                have hfin : (⟨j + 1, by omega⟩ : Fin P.1.verts.length) = ⟨kP, hkP⟩ := hinj hpk
                exact congrArg Fin.val hfin
              obtain ⟨hj_lt, hj_RA⟩ := hkP_lt j (by omega)
              refine ⟨hn2, ?_, ?_⟩
              · change vn1 ∈ X; exact hPx ▸ hxPX P
              · convert hj_RA using 1; exact Subtype.ext hget1.symm
            · left
              obtain ⟨a0, ha0, hreach⟩ := hn_RA
              have harcT : (T.verts[n], T.verts[n + 1]) ∈ T.arcSet := by
                rw [Trail.mem_arcSet_iff, Trail.arcList_def]
                have hlen : n < (T.verts.zip T.verts.tail).length := by
                  rw [List.length_zip, List.length_tail]; omega
                have hzip : (T.verts.zip T.verts.tail)[n] = (T.verts[n], T.verts[n + 1]) := by
                  rw [List.getElem_zip, List.getElem_tail]
                exact hzip ▸ List.getElem_mem hlen
              exact ⟨a0, ha0, hreach.tail ⟨⟨hadj, Or.inl harcT⟩⟩ hvn1X⟩
          · left
            rcases mem_trailArcSet_iff.mp hback_arc with ⟨P', hP', harc'⟩
            have hmem𝒫 : P' ∈ 𝒫T := ⟨hP', T.verts[n],
              Trail.mem_vertSet_iff.mpr (List.getElem_mem hn_prev),
              (Trail.vertSet_of_mem_arcSet harc').2⟩
            let P : h𝒫T_fin.toFinset := ⟨P', h𝒫T_fin.mem_toFinset.mpr hmem𝒫⟩
            obtain ⟨kP, hkP, hkxP, hkP_lt, hkP_gt⟩ := hP_idx_prop P
            rw [Trail.mem_arcSet_iff, Trail.arcList_def] at harc'
            obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp harc'
            rw [List.length_zip, List.length_tail] at hj
            have hzip : (P'.verts.zip P'.verts.tail)[j] =
                (P'.verts[j]'(by omega), P'.verts.tail[j]'(by rw [List.length_tail]; omega)) :=
              List.getElem_zip
            rw [hzip, List.getElem_tail] at hje
            have hget1 : P'.verts[j] = T.verts[n + 1] := (Prod.ext_iff.mp hje).1
            have hget2 : P'.verts[j + 1] = T.verts[n] := (Prod.ext_iff.mp hje).2
            have hj1_lt : j + 1 < P'.verts.length := by omega
            have hlt_kP : j + 1 < kP := by
              by_contra hge
              rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
              · have hnotX : (⟨T.verts[n], hmem_C_of_T
                    (Trail.mem_vertSet_iff.mpr (List.getElem_mem hn_prev))⟩ : C) ∉ X :=
                  hn_RA.choose_spec.2.target_notMem
                apply hnotX
                have hsub : (⟨T.verts[n], hmem_C_of_T
                    (Trail.mem_vertSet_iff.mpr (List.getElem_mem hn_prev))⟩ : C) = xP P := by
                  apply Subtype.ext
                  change T.verts[n] = (xP P).1
                  rw [← hget2, hkxP]; subst heq; rfl
                exact hsub ▸ hxPX P
              · apply hkP_gt (j + 1) hgt hj1_lt
                convert hn_RA using 1; exact Subtype.ext hget2
            obtain ⟨hj_lt, hj_RA⟩ := hkP_lt j (by omega)
            convert hj_RA using 1; exact Subtype.ext hget1.symm
        · exact Or.inl hn1_RA
    have hlast : T.verts.length - 1 < T.verts.length :=
      Nat.sub_lt T.verts_pos_length Nat.one_pos
    rcases hT_inv (T.verts.length - 1) hlast with hlast_RA | ⟨hm1, _, _⟩
    · obtain ⟨a0, ha0, hreach⟩ := hlast_RA
      have hter_eq : T.verts[T.verts.length - 1] = T.terVert :=
        (Trail.terVert_eq_getLast_idx T).symm
      have hb0 : (⟨T.verts[T.verts.length - 1],
          hmem_C_of_T (Trail.mem_vertSet_iff.mpr (List.getElem_mem hlast))⟩ : C) ∈ BC := by
        rw [hBC_mem]; exact Or.inl hter_eq
      exact hX_sep _ ha0 _ hb0 hreach
    · omega
  have hm_le_AC : m ≤ AC.card := by
    have ha_inj : Function.Injective a := fun i j hij ↦ by
      by_contra hne
      have hi : a i ∈ (Qw i).vertices := @Quiver.Path.start_mem_vertices C ⟨Qrel⟩ _ _ (Qw i)
      have hj : a j ∈ (Qw j).vertices := @Quiver.Path.start_mem_vertices C ⟨Qrel⟩ _ _ (Qw j)
      have hj' : a i ∈ (Qw j).vertices := by rw [hij]; exact hj
      exact List.disjoint_left.mp (hdisjQw hne) hi hj'
    have hcard := @Finset.card_le_card_of_injOn (Fin m) C Finset.univ AC a
      (fun i _ ↦ ha i) fun i _ j _ h ↦ ha_inj h
    simpa [Fintype.card_fin] using hcard
  have hm_eq_AC : m = AC.card := le_antisymm hm_le_AC (hAC_card ▸ hm_ge)
  have ha_bij : Function.Bijective (fun i : Fin m ↦ (⟨a i, ha i⟩ : AC)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ by
      by_contra hne
      have hi : a i ∈ (Qw i).vertices := @Quiver.Path.start_mem_vertices C ⟨Qrel⟩ _ _ (Qw i)
      have hj : a j ∈ (Qw j).vertices := @Quiver.Path.start_mem_vertices C ⟨Qrel⟩ _ _ (Qw j)
      have heq : a i = a j := Subtype.ext_iff.mp hij
      have hj' : a i ∈ (Qw j).vertices := by rw [heq]; exact hj
      exact List.disjoint_left.mp (hdisjQw hne) hi hj', by simp [hm_eq_AC]⟩
  have hb_bij : Function.Bijective (fun i : Fin m ↦ (⟨b i, hb i⟩ : BC)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ by
      by_contra hne
      have hi : b i ∈ (Qw i).vertices := @Quiver.Path.end_mem_vertices C ⟨Qrel⟩ _ _ (Qw i)
      have hj : b j ∈ (Qw j).vertices := @Quiver.Path.end_mem_vertices C ⟨Qrel⟩ _ _ (Qw j)
      have heq : b i = b j := Subtype.ext_iff.mp hij
      have hj' : b i ∈ (Qw j).vertices := by rw [heq]; exact hj
      exact List.disjoint_left.mp (hdisjQw hne) hi hj', by simp [hm_eq_AC, hAC_card, hBC_card]⟩
  let _quivV : Quiver V := ⟨L.D.AdjHom⟩
  let incl : @Prefunctor C ⟨Qrel⟩ V ⟨L.D.AdjHom⟩ :=
    @Prefunctor.mk C ⟨Qrel⟩ V ⟨L.D.AdjHom⟩ Subtype.val fun e ↦ ⟨e.down.1⟩
  let qi : Fin m → Trail V := fun i ↦
    trailOfArrowWalk (@Prefunctor.mapPath C ⟨Qrel⟩ V ⟨L.D.AdjHom⟩ incl _ _ (Qw i))
  have hqi_inVert : ∀ i : Fin m, (qi i).inVert = (a i).1 := fun i ↦ by
    have hhd : (qi i).verts.head? = some (a i).1 := by
      change (trailOfArrowWalk (@Prefunctor.mapPath C ⟨Qrel⟩ V ⟨L.D.AdjHom⟩ incl _ _
        (Qw i))).verts.head? = some (incl.obj (a i))
      rw [verts_trailOfArrowWalk, TauCeti.ArrowWalk.vertices,
        @Prefunctor.vertices_mapPath C V ⟨Qrel⟩ ⟨L.D.AdjHom⟩ incl _ _ (Qw i),
        List.head?_map, @Quiver.Path.vertices_head? C ⟨Qrel⟩ (a i) (b i) (Qw i)]
      rfl
    have hhd' : (qi i).verts.head? = some (qi i).inVert := by
      rw [Trail.inVert_eq_head, List.head?_eq_some_head]
    exact Option.some.inj (hhd'.symm.trans hhd)
  have hqi_terVert : ∀ i : Fin m, (qi i).terVert = (b i).1 := fun i ↦ by
    have hgl : (qi i).verts.getLast? = some (b i).1 := by
      change (trailOfArrowWalk (@Prefunctor.mapPath C ⟨Qrel⟩ V ⟨L.D.AdjHom⟩ incl _ _
        (Qw i))).verts.getLast? = some (incl.obj (b i))
      rw [verts_trailOfArrowWalk, TauCeti.ArrowWalk.vertices,
        @Prefunctor.vertices_mapPath C V ⟨Qrel⟩ ⟨L.D.AdjHom⟩ incl _ _ (Qw i),
        List.getLast?_map, TauCeti.ArrowWalk.vertices_getLast? (Qw i)]
      rfl
    have hgl' : (qi i).verts.getLast? = some (qi i).terVert := by
      rw [Trail.terVert_def, List.getLast?_eq_some_getLast]
    exact Option.some.inj (hgl'.symm.trans hgl)
  let 𝒬 : Set (Trail V) := Set.range qi
  refine ⟨𝒬, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine trailOfArrowWalk_isXYPath (fun v hv u h ↦ L.no_in_A hv h)
      (fun u hu w h ↦ L.no_out_B hu h) ?_ ?_ ?_
    · rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices,
        @Prefunctor.vertices_mapPath C V ⟨Qrel⟩ ⟨L.D.AdjHom⟩ incl _ _ (Qw i)]
      exact ((TauCeti.ArrowWalk.isPath_def _).mp (hQw_path i)).map Subtype.val_injective
    · rcases (hAC_mem (a i)).mp (ha i) with h | h
      · change (a i).1 ∈ L.A; exact h ▸ hT.1.inVert_mem_hatA.1
      · rcases mem_inSet_iff.mp h with ⟨P, hP, hPin⟩
        change (a i).1 ∈ L.A; exact hPin ▸ (isXYPath_iff.mp (L.isPartialLinkage.1 P hP.1)).2.1
    · rcases (hBC_mem (b i)).mp (hb i) with h | h
      · change (b i).1 ∈ L.B; exact h ▸ hT.2.1
      · rcases mem_terSet_iff.mp h with ⟨P, hP, hPter⟩
        change (b i).1 ∈ L.B; exact hPter ▸ (isXYPath_iff.mp (L.isPartialLinkage.1 P hP.1)).2.2.1
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg qi h)
    rw [Set.disjoint_left]
    intro v hvi hvj
    simp only [qi, Trail.mem_vertSet_iff, verts_trailOfArrowWalk,
      @Prefunctor.vertices_mapPath C V ⟨Qrel⟩ ⟨L.D.AdjHom⟩ incl _ _] at hvi hvj
    rw [List.mem_map] at hvi hvj
    obtain ⟨x, hx, rfl⟩ := hvi
    obtain ⟨y, hy, hyx⟩ := hvj
    exact hdisjQw hij hx (Subtype.ext hyx.symm ▸ hy)
  · rintro v hv
    rcases mem_trailVertSet_iff.mp hv with ⟨_, ⟨i, rfl⟩, hvq⟩
    simp only [qi, Trail.mem_vertSet_iff, verts_trailOfArrowWalk,
      @Prefunctor.vertices_mapPath C V ⟨Qrel⟩ ⟨L.D.AdjHom⟩ incl _ _] at hvq
    rw [List.mem_map] at hvq
    obtain ⟨x, _, rfl⟩ := hvq
    exact x.2
  · ext v
    simp only [𝒬, mem_inSet_iff, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩; rw [hqi_inVert i]; exact (hAC_mem (a i)).mp (ha i)
    · intro hv
      have hvC : v ∈ C := by
        rcases hv with rfl | hv'
        · exact hmem_C_of_T T.inVert_mem_vertSet
        · rcases mem_inSet_iff.mp hv' with ⟨P, hP, rfl⟩
          exact hmem_C_of_P hP P.inVert_mem_vertSet
      obtain ⟨i, hi⟩ := ha_bij.2 ⟨⟨v, hvC⟩, (hAC_mem ⟨v, hvC⟩).mpr hv⟩
      exact ⟨i, (hqi_inVert i).trans (congrArg Subtype.val (congrArg Subtype.val hi))⟩
  · ext v
    simp only [𝒬, mem_terSet_iff, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩; rw [hqi_terVert i]; exact (hBC_mem (b i)).mp (hb i)
    · intro hv
      have hvC : v ∈ C := by
        rcases hv with rfl | hv'
        · exact hmem_C_of_T T.terVert_mem_vertSet
        · rcases mem_terSet_iff.mp hv' with ⟨P, hP, rfl⟩
          exact hmem_C_of_P hP P.terVert_mem_vertSet
      obtain ⟨i, hi⟩ := hb_bij.2 ⟨⟨v, hvC⟩, (hBC_mem ⟨v, hvC⟩).mpr hv⟩
      exact ⟨i, (hqi_terVert i).trans (congrArg Subtype.val (congrArg Subtype.val hi))⟩

/-- If `𝒯` is a set of strongly disjoint `L`-augmenting trails, then there exists a partial
linkage `Q` in `L.toWeb` with `inSet Q = inSet L.P ∪ inSet 𝒯` and
`terSet Q = terSet L.P ∪ terSet 𝒯` (`arXiv:2410.19583v2`, Section 3.1, `lem: augmenting mass`). -/
theorem exists_partialLinkage_augmenting (L : PartiallyLinkedWeb V) {𝒯 : Set (Trail V)}
    (hstrong : AreStronglyDisjoint L 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsAugmentingTrail L T) :
    ∃ Q : Set (Trail V), IsPartialLinkage L.toWeb Q ∧
      inSet Q = inSet L.P ∪ inSet 𝒯 ∧ terSet Q = terSet L.P ∪ terSet 𝒯 := by
  classical
  let 𝒬T : ∀ T : ↥𝒯, Set (Trail V) := fun T ↦
    (single_trail_augmenting_local L (h𝒯 T.1 T.2)).choose
  have h𝒬T_spec : ∀ T : ↥𝒯,
      (∀ Q ∈ 𝒬T T, IsXYPath L.D L.A L.B Q) ∧
      AreDisjoint (𝒬T T) ∧
      trailVertSet (𝒬T T) ⊆ trailVertSet (pathsMeeting L T.1) ∪ T.1.vertSet ∧
      inSet (𝒬T T) = insert T.1.inVert (inSet (pathsMeeting L T.1)) ∧
      terSet (𝒬T T) = insert T.1.terVert (terSet (pathsMeeting L T.1)) :=
    fun T ↦ (single_trail_augmenting_local L (h𝒯 T.1 T.2)).choose_spec
  let 𝒫Used : Set (Trail V) := ⋃ T ∈ 𝒯, pathsMeeting L T
  let Q : Set (Trail V) := (L.P \ 𝒫Used) ∪ ⋃ T : ↥𝒯, 𝒬T T
  have hcomp_disj : ∀ T₁ T₂ : ↥𝒯, T₁ ≠ T₂ →
      Disjoint (trailVertSet (pathsMeeting L T₁.1) ∪ T₁.1.vertSet)
        (trailVertSet (pathsMeeting L T₂.1) ∪ T₂.1.vertSet) := by
    intro T₁ T₂ hne
    have hTne : T₁.1 ≠ T₂.1 := fun h ↦ hne (Subtype.ext h)
    have hsp := hstrong T₁.2 T₂.2 hTne
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, hsp.1⟩⟩
    · rw [Set.disjoint_left]
      intro v hv₁ hv₂
      rcases mem_trailVertSet_iff.mp hv₁ with ⟨P₁, ⟨hP₁, hTP₁⟩, hvP₁⟩
      rcases mem_trailVertSet_iff.mp hv₂ with ⟨P₂, ⟨hP₂, hTP₂⟩, hvP₂⟩
      have hPeq : P₁ = P₂ := by
        by_contra hPne
        exact Set.disjoint_left.mp (L.isPartialLinkage.2 hP₁ hP₂ hPne) hvP₁ hvP₂
      subst hPeq
      exact hsp.2 ⟨P₁, hP₁, hTP₁, hTP₂⟩
    · rw [Set.disjoint_left]
      intro v hv₁ hv₂
      rcases mem_trailVertSet_iff.mp hv₁ with ⟨P, ⟨hP, hTP₁⟩, hvP⟩
      exact hsp.2 ⟨P, hP, hTP₁, ⟨v, hv₂, hvP⟩⟩
    · rw [Set.disjoint_left]
      intro v hv₁ hv₂
      rcases mem_trailVertSet_iff.mp hv₂ with ⟨P, ⟨hP, hTP₂⟩, hvP⟩
      exact hsp.2 ⟨P, hP, ⟨v, hv₁, hvP⟩, hTP₂⟩
  have hrem_disj : ∀ P ∈ L.P \ 𝒫Used, ∀ T : ↥𝒯,
      Disjoint P.vertSet (trailVertSet (pathsMeeting L T.1) ∪ T.1.vertSet) := by
    intro P ⟨hP, hPnot⟩ T
    rw [Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hvP hvU
      rcases mem_trailVertSet_iff.mp hvU with ⟨P', ⟨hP', hTP'⟩, hvP'⟩
      have hPeq : P = P' := by
        by_contra hPne
        exact Set.disjoint_left.mp (L.isPartialLinkage.2 hP hP' hPne) hvP hvP'
      subst hPeq
      exact hPnot (Set.mem_biUnion T.2 ⟨hP, hTP'⟩)
    · rw [Set.disjoint_left]
      intro v hvP hvT
      exact hPnot (Set.mem_biUnion T.2 ⟨hP, v, hvT, hvP⟩)
  refine ⟨Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro q (⟨hq, _⟩ | hq)
    · exact L.isPartialLinkage.1 q hq
    · rcases Set.mem_iUnion.mp hq with ⟨T, hqT⟩
      exact (h𝒬T_spec T).1 q hqT
  · rintro q₁ hq₁ q₂ hq₂ hne
    rcases hq₁ with ⟨hq₁P, hq₁not⟩ | hq₁T <;> rcases hq₂ with ⟨hq₂P, hq₂not⟩ | hq₂T
    · exact L.isPartialLinkage.2 hq₁P hq₂P hne
    · rcases Set.mem_iUnion.mp hq₂T with ⟨T₂, hq₂T₂⟩
      exact (hrem_disj q₁ ⟨hq₁P, hq₁not⟩ T₂).mono_right fun v hv ↦
        (h𝒬T_spec T₂).2.2.1 (mem_trailVertSet_iff.mpr ⟨q₂, hq₂T₂, hv⟩)
    · rcases Set.mem_iUnion.mp hq₁T with ⟨T₁, hq₁T₁⟩
      exact (hrem_disj q₂ ⟨hq₂P, hq₂not⟩ T₁).symm.mono_left fun v hv ↦
        (h𝒬T_spec T₁).2.2.1 (mem_trailVertSet_iff.mpr ⟨q₁, hq₁T₁, hv⟩)
    · rcases Set.mem_iUnion.mp hq₁T with ⟨T₁, hq₁T₁⟩
      rcases Set.mem_iUnion.mp hq₂T with ⟨T₂, hq₂T₂⟩
      by_cases hT : T₁ = T₂
      · subst hT; exact (h𝒬T_spec T₁).2.1 hq₁T₁ hq₂T₂ hne
      · exact (hcomp_disj T₁ T₂ hT).mono
          (fun v hv ↦ (h𝒬T_spec T₁).2.2.1 (mem_trailVertSet_iff.mpr ⟨q₁, hq₁T₁, hv⟩))
          (fun v hv ↦ (h𝒬T_spec T₂).2.2.1 (mem_trailVertSet_iff.mpr ⟨q₂, hq₂T₂, hv⟩))
  · ext v
    simp only [Q, mem_inSet_iff, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion]
    constructor
    · rintro ⟨q, ⟨hqP, _⟩ | ⟨T, hqT⟩, rfl⟩
      · exact Or.inl ⟨q, hqP, rfl⟩
      · have hmem : q.inVert ∈ inSet (𝒬T T) := ⟨q, hqT, rfl⟩
        rw [(h𝒬T_spec T).2.2.2.1] at hmem
        rcases hmem with h | ⟨P, hP, hPin⟩
        · exact Or.inr ⟨T.1, T.2, h.symm⟩
        · exact Or.inl ⟨P, hP.1, hPin⟩
    · rintro (⟨P, hP, rfl⟩ | ⟨T, hTmem, rfl⟩)
      · by_cases hPused : P ∈ 𝒫Used
        · rcases Set.mem_iUnion₂.mp hPused with ⟨T, hTmem, hPT⟩
          have hmem : P.inVert ∈ insert T.inVert (inSet (pathsMeeting L T)) :=
            Or.inr ⟨P, hPT, rfl⟩
          rw [← (h𝒬T_spec ⟨T, hTmem⟩).2.2.2.1] at hmem
          rcases mem_inSet_iff.mp hmem with ⟨q, hqT, hqin⟩
          exact ⟨q, Or.inr ⟨⟨T, hTmem⟩, hqT⟩, hqin⟩
        · exact ⟨P, Or.inl ⟨hP, hPused⟩, rfl⟩
      · have hmem : T.inVert ∈ insert T.inVert (inSet (pathsMeeting L T)) := Or.inl rfl
        rw [← (h𝒬T_spec ⟨T, hTmem⟩).2.2.2.1] at hmem
        rcases mem_inSet_iff.mp hmem with ⟨q, hqT, hqin⟩
        exact ⟨q, Or.inr ⟨⟨T, hTmem⟩, hqT⟩, hqin⟩
  · ext v
    simp only [Q, mem_terSet_iff, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion]
    constructor
    · rintro ⟨q, ⟨hqP, _⟩ | ⟨T, hqT⟩, rfl⟩
      · exact Or.inl ⟨q, hqP, rfl⟩
      · have hmem : q.terVert ∈ terSet (𝒬T T) := ⟨q, hqT, rfl⟩
        rw [(h𝒬T_spec T).2.2.2.2] at hmem
        rcases hmem with h | ⟨P, hP, hPter⟩
        · exact Or.inr ⟨T.1, T.2, h.symm⟩
        · exact Or.inl ⟨P, hP.1, hPter⟩
    · rintro (⟨P, hP, rfl⟩ | ⟨T, hTmem, rfl⟩)
      · by_cases hPused : P ∈ 𝒫Used
        · rcases Set.mem_iUnion₂.mp hPused with ⟨T, hTmem, hPT⟩
          have hmem : P.terVert ∈ insert T.terVert (terSet (pathsMeeting L T)) :=
            Or.inr ⟨P, hPT, rfl⟩
          rw [← (h𝒬T_spec ⟨T, hTmem⟩).2.2.2.2] at hmem
          rcases mem_terSet_iff.mp hmem with ⟨q, hqT, hqter⟩
          exact ⟨q, Or.inr ⟨⟨T, hTmem⟩, hqT⟩, hqter⟩
        · exact ⟨P, Or.inl ⟨hP, hPused⟩, rfl⟩
      · have hmem : T.terVert ∈ insert T.terVert (terSet (pathsMeeting L T)) := Or.inl rfl
        rw [← (h𝒬T_spec ⟨T, hTmem⟩).2.2.2.2] at hmem
        rcases mem_terSet_iff.mp hmem with ⟨q, hqT, hqter⟩
        exact ⟨q, Or.inr ⟨⟨T, hTmem⟩, hqT⟩, hqter⟩

end Lemma3_3

end Papers.arxiv_2410_19583
