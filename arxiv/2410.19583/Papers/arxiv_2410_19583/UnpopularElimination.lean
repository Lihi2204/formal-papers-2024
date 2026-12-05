module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v1, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.Section3_1End

/-!
# Section 3.2 (Part 1): Unpopular-Vertex Elimination Recursion

Formalization under standard Lean axioms of the first half of Section 3.2 ("Elimination of
unpopular vertices in $\omega$ steps") of Attila Joó,
*Hindrance from a wasteful partial linkage* (`arXiv:2410.19583v1`). The key induction lemma
(`lem: key lemma`) and its corollaries live in `Section3_2End.lean`.

1. **Recursive sequence `iterWeb`**: given a partially linked web `L`, we define
   `stepWeb M` and `iterWeb L n = (D_n, A, B_n, P_n)` by
   $B_{n+1} = (B_n \setminus (U_n \setminus A)) \cup N^-_{D_n}(U_n)$, deleting outgoing edges
   of $N^-_{D_n}(U_n)$ from $D_n$, and truncating each path $P \in \mathcal{P}_n$ at its first
   vertex in $B_{n+1}$.
2. **Invariance of $\widehat{A}_n$ (`iterWeb_hatA`)**: `inSet (iterWeb L n).P = inSet L.P` and
   `(iterWeb L n).hatA = L.hatA` for every $n < \omega$.
3. **Separation property (`iterWeb_separates`)**:
   `IsSeparator L.D L.A (iterWeb L k).B (iterWeb L n).B` for all $k \le n$ (and hence
   `(iterWeb L n).B` separates `L.B` from `L.A` in `L.D`).
4. **Alternating-trail preservation (`iterWeb_remains_alternatingTrail`)**: both preservation
   directions between `(iterWeb L n)`-alternating trails and `(iterWeb L (n + 1))`-alternating
   trails with respect to $W_n = V(\mathcal{P}_n) \setminus V(\mathcal{P}_{n+1})$ and
   $N^-_{D_n}(U_n)$.
5. **Unpopular-target contradiction (`no_lot_trail_to_Un`)**: single-step contradiction from a
   $\kappa$-sized family of `M`-augmenting trails terminating in `M.unpopularSet` that are
   disjoint except possibly at a common terminal vertex.

## Main declarations

- `Papers.arxiv_2410_19583.stepWeb`, `Papers.arxiv_2410_19583.iterWeb`,
  `Papers.arxiv_2410_19583.Wn`
- `Papers.arxiv_2410_19583.iterWeb_hatA`, `Papers.arxiv_2410_19583.iterWeb_separates`
- `Papers.arxiv_2410_19583.iterWeb_remains_alternatingTrail`
- `Papers.arxiv_2410_19583.stopPred`,
  `Papers.arxiv_2410_19583.exists_stopPred_of_not_augmenting_stepWeb`,
  `Papers.arxiv_2410_19583.forward_extend_to_Un`,
  `Papers.arxiv_2410_19583.isAlternatingTrail_prefixUpTo_of_fresh`,
  `Papers.arxiv_2410_19583.isAugmentingTrail_prefixUpTo_snoc_forward`,
  `Papers.arxiv_2410_19583.no_lot_trail_to_Un`

## Source correspondence

- Section 3.2 (`arXiv:2410.19583v1`): recursive construction (`iterWeb`, `Wn`),
  `obs: A hat unchanged` (`iterWeb_hatA`), `obs: separates n` (`iterWeb_separates`),
  `lem: remains alternating trail` (`iterWeb_remains_alternatingTrail`), and
  `clm: no lot trail to Un` (`no_lot_trail_to_Un`).

## Formalization Notes

None for the statements in this module; `stopPred` and `isAugmentingTrail_prefixUpTo_snoc_forward`
supply the go-back-preserving prefix truncation needed in `Section3_2End.lean`
(`README.md#formalization-notes` Item 2).
-/

@[expose] public section

namespace Papers.arxiv_2410_19583

open Cardinal Ordinal Set

universe u

section StepConstruction

variable {V : Type u}

/-- The target vertex set $B' = (B \setminus (U_{\mathcal{M}} \setminus A)) \cup
N^-_{D}(U_{\mathcal{M}})$ produced by one elimination step `stepWeb M`. -/
def stepWebB (M : PartiallyLinkedWeb V) : Set V :=
  (M.B \ (M.unpopularSet \ M.A)) ∪ strictInNeigh M.D M.unpopularSet

/-- Definitional unfolding of `stepWebB`. -/
lemma stepWebB_def (M : PartiallyLinkedWeb V) :
    stepWebB M = (M.B \ (M.unpopularSet \ M.A)) ∪ strictInNeigh M.D M.unpopularSet := rfl

/-- `stepWebB M` separates `M.B` from `M.A` in `M.D`. -/
theorem stepWebB_isSeparator (M : PartiallyLinkedWeb V) : IsSeparator M.D M.A M.B (stepWebB M) := by
  intro P hP
  have hP_xy := isXYPath_iff.mp hP
  have hterB : P.terVert ∈ M.B := hP_xy.2.2.1
  by_cases hterB' : P.terVert ∈ stepWebB M
  · exact ⟨P.terVert, P.terVert_mem_vertSet, hterB'⟩
  · have hter_in_U : P.terVert ∈ M.unpopularSet := by
      by_contra hnotU
      apply hterB'
      exact Or.inl ⟨hterB, fun h ↦ hnotU h.1⟩
    have hnot_A : P.terVert ∉ M.A := by
      intro hA
      apply hterB'
      exact Or.inl ⟨hterB, fun h ↦ h.2 hA⟩
    have hnt : 2 ≤ P.verts.length := by
      by_contra hlt
      have hlen1 : P.verts.length = 1 := by have := P.verts_pos_length; omega
      have heq : P.inVert = P.terVert := by
        rw [Trail.inVert_eq_verts_zero, Trail.terVert_eq_getLast_idx]
        congr 1; omega
      exact hnot_A (heq ▸ hP_xy.2.1)
    let k := P.verts.length - 2
    have hk1 : k + 1 < P.verts.length := by omega
    have hlast : P.verts[k + 1]'hk1 = P.terVert := by
      rw [Trail.terVert_eq_getLast_idx]; congr 1; omega
    have hadj : M.D.Adj P.verts[k] P.verts[k + 1] :=
      List.isChain_iff_getElem.mp hP_xy.1.1.1 k hk1
    by_cases hkU : P.verts[k] ∈ M.unpopularSet
    · exact (M.no_out_B (M.unpopularSet_subset_hatB hkU).1 (hlast ▸ hadj)).elim
    · exact ⟨P.verts[k], Trail.mem_vertSet_iff.mpr (List.getElem_mem (by omega)),
        Or.inr ⟨hkU, P.terVert, hter_in_U, hlast ▸ hadj⟩⟩

/-- Single recursion step $\mathcal{L}_{n+1} = (D_{n+1}, A, B_{n+1}, \mathcal{P}_{n+1})$ from
a partially linked web `M = (D_n, A, B_n, P_n)`:
- $B_{n+1} := (B_n \setminus (U_n \setminus A)) \cup N^-_{D_n}(U_n)$,
- $D_{n+1}$ is obtained from $D_n$ by deleting all outgoing arcs from $N^-_{D_n}(U_n)$,
- $\mathcal{P}_{n+1}$ consists of the initial segments of paths in $\mathcal{P}_n$ up to their
  first vertex in $B_{n+1}$. -/
noncomputable def stepWeb (M : PartiallyLinkedWeb V) : PartiallyLinkedWeb V :=
  let Nin : Set V := strictInNeigh M.D M.unpopularSet
  let B' : Set V := stepWebB M
  let D' : Digraph V := ⟨fun u v ↦ M.D.Adj u v ∧ u ∉ Nin⟩
  let P' : Set (Trail V) :=
    Set.range fun P : ↥M.P ↦
      P.1.initialSegmentTo B' (stepWebB_isSeparator M P.1 (M.isPartialLinkage.1 P.1 P.2))
  { D := D'
    A := M.A
    B := B'
    isOriented := fun _ _ huv hvu ↦ M.isOriented huv.1 hvu.1
    no_in_A := fun _ _ hv ⟨hadj, _⟩ ↦ M.no_in_A hv hadj
    no_out_B := fun u v hu ⟨hadj, hnot⟩ ↦ by
      rcases hu with ⟨huB, _⟩ | huNin
      · exact M.no_out_B huB hadj
      · exact hnot huNin
    P := P'
    isPartialLinkage := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨⟨P, hP⟩, rfl⟩
        set hne := stepWebB_isSeparator M P (M.isPartialLinkage.1 P hP)
        set k := P.firstIndexIn B' hne
        have hk_lt : k < P.verts.length := P.firstIndexIn_lt B' hne
        have hP_xy := isXYPath_iff.mp (M.isPartialLinkage.1 P hP)
        refine isXYPath_iff.mpr ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · change IsTrail D' (P.initialSegmentTo B' hne)
          rw [isTrail_def, Trail.initialSegmentTo_def, Trail.verts_prefixUpTo]
          refine ⟨?_, (hP_xy.1.1.prefixUpTo k).2⟩
          rw [List.isChain_iff_getElem]
          intro i hi
          rw [List.length_take] at hi
          have hi_lt : i + 1 < k + 1 := by omega
          have hi_P : i + 1 < P.verts.length := by omega
          have hget1 : (P.verts.take (k + 1))[i]'(by rw [List.length_take]; omega) = P.verts[i] :=
            List.getElem_take
          have hget2 : (P.verts.take (k + 1))[i + 1]'(by rw [List.length_take]; omega) =
              P.verts[i + 1] := List.getElem_take
          rw [hget1, hget2]
          refine ⟨List.isChain_iff_getElem.mp hP_xy.1.1.1 i hi_P, fun huNin ↦ ?_⟩
          exact P.verts_notMem_of_lt_firstIndexIn B' hne (by omega) (Or.inr huNin)
        · exact hP_xy.1.2.sublist
            (by simp [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.take_sublist])
        · simpa [Trail.initialSegmentTo_def] using hP_xy.2.1
        · exact P.terVert_initialSegmentTo_mem B' hne
        · intro x hx
          change x ∈ (P.initialSegmentTo B' hne).interiorVerts at hx
          rw [Trail.mem_interiorVerts_iff] at hx
          rcases hx with ⟨i, hi0, hilt, hix⟩
          rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.length_take] at hilt
          have hik : i < k := by omega
          have hiP : i < P.verts.length := hik.trans hk_lt
          have hget : (P.initialSegmentTo B' hne).verts[i] = P.verts[i] := by
            simp [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.getElem_take]
          rw [← hix, hget]
          rintro (hxA | hxB')
          · have hx_int : P.verts[i] ∈ P.interiorVerts :=
              P.mem_interiorVerts_iff.mpr ⟨i, hi0, by omega, rfl⟩
            exact hP_xy.2.2.2 _ hx_int (Or.inl hxA)
          · exact P.verts_notMem_of_lt_firstIndexIn B' hne hik hxB'
      · rintro _ ⟨⟨P₁, hP₁⟩, rfl⟩ _ ⟨⟨P₂, hP₂⟩, rfl⟩ hne
        have hPne : P₁ ≠ P₂ := fun h ↦ hne (by subst h; rfl)
        exact (M.isPartialLinkage.2 hP₁ hP₂ hPne).mono
          (Trail.vertSet_initialSegmentTo_subset _ _ _)
          (Trail.vertSet_initialSegmentTo_subset _ _ _) }

/-- Definitional characterization of `(stepWeb M).A = M.A`. -/
@[simp] theorem stepWeb_A (M : PartiallyLinkedWeb V) : (stepWeb M).A = M.A := rfl

/-- Definitional characterization of `(stepWeb M).B = stepWebB M`. -/
@[simp] theorem stepWeb_B (M : PartiallyLinkedWeb V) : (stepWeb M).B = stepWebB M := rfl

/-- Definitional characterization of `(stepWeb M).D`. -/
@[simp] theorem stepWeb_D_adj (M : PartiallyLinkedWeb V) (u v : V) :
    (stepWeb M).D.Adj u v ↔ M.D.Adj u v ∧ u ∉ strictInNeigh M.D M.unpopularSet := Iff.rfl

/-- `stepWeb M` has digraph `≤ M.D`. -/
theorem stepWeb_D_le (M : PartiallyLinkedWeb V) : (stepWeb M).D ≤ M.D :=
  fun _ _ h ↦ h.1

/-- Path-truncation characterization for `(stepWeb M).P`. -/
theorem mem_stepWeb_P_iff (M : PartiallyLinkedWeb V) {Q : Trail V} :
    Q ∈ (stepWeb M).P ↔ ∃ P ∈ M.P, ∃ hne : (P.vertSet ∩ (stepWeb M).B).Nonempty,
      Q = P.initialSegmentTo (stepWeb M).B hne := by
  simp only [stepWeb, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP, stepWebB_isSeparator M P (M.isPartialLinkage.1 P hP), rfl⟩
  · rintro ⟨P, hP, hne, rfl⟩
    exact ⟨P, hP, rfl⟩

/-- `stepWeb M` preserves `inSet P`. -/
@[simp] theorem stepWeb_inSet (M : PartiallyLinkedWeb V) : inSet (stepWeb M).P = inSet M.P := by
  ext v
  simp only [mem_inSet_iff]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rcases (mem_stepWeb_P_iff M).mp hQ with ⟨P, hP, hne, rfl⟩
    exact ⟨P, hP, Trail.inVert_initialSegmentTo P _ hne⟩
  · rintro ⟨P, hP, rfl⟩
    have hne := stepWebB_isSeparator M P (M.isPartialLinkage.1 P hP)
    exact ⟨P.initialSegmentTo (stepWeb M).B hne,
      (mem_stepWeb_P_iff M).mpr ⟨P, hP, hne, rfl⟩,
      Trail.inVert_initialSegmentTo P _ hne⟩

/-- `stepWeb M` preserves `hatA`. -/
@[simp] theorem stepWeb_hatA (M : PartiallyLinkedWeb V) : (stepWeb M).hatA = M.hatA := by
  simp [PartiallyLinkedWeb.hatA_def]

/-- Every vertex in `trailVertSet (stepWeb M).P` belongs to `trailVertSet M.P`. -/
theorem trailVertSet_stepWeb_subset (M : PartiallyLinkedWeb V) :
    trailVertSet (stepWeb M).P ⊆ trailVertSet M.P := by
  intro v hv
  rcases mem_trailVertSet_iff.mp hv with ⟨Q, hQ, hvQ⟩
  rcases (mem_stepWeb_P_iff M).mp hQ with ⟨P, hP, _, rfl⟩
  exact mem_trailVertSet_iff.mpr ⟨P, hP, Trail.vertSet_initialSegmentTo_subset _ _ _ hvQ⟩

/-- Every arc in `trailArcSet (stepWeb M).P` belongs to `trailArcSet M.P`. -/
theorem trailArcSet_stepWeb_subset (M : PartiallyLinkedWeb V) :
    trailArcSet (stepWeb M).P ⊆ trailArcSet M.P := by
  intro e he
  rcases mem_trailArcSet_iff.mp he with ⟨Q, hQ, heQ⟩
  rcases (mem_stepWeb_P_iff M).mp hQ with ⟨P, hP, _, rfl⟩
  exact mem_trailArcSet_iff.mpr ⟨P, hP, Trail.arcSet_initialSegmentTo_subset _ _ _ heQ⟩

/-- `stepWeb_B` separation in `M.D`. -/
theorem stepWeb_isSeparator (M : PartiallyLinkedWeb V) :
    IsSeparator M.D M.A M.B (stepWeb M).B :=
  stepWebB_isSeparator M

/-- The discarded vertex set $W_{\mathcal{M}} := V(\mathcal{P}) \setminus V(\mathcal{P}')$ of a
single elimination step `stepWeb M`. -/
noncomputable def stepWn (M : PartiallyLinkedWeb V) : Set V :=
  trailVertSet M.P \ trailVertSet (stepWeb M).P

/-- Definitional unfolding of `stepWn`. -/
lemma stepWn_def (M : PartiallyLinkedWeb V) :
    stepWn M = trailVertSet M.P \ trailVertSet (stepWeb M).P := rfl

/-- `V(\mathcal{P}') \cup W_{\mathcal{M}} = V(\mathcal{P})`. -/
theorem mem_trailVertSet_union_stepWn (M : PartiallyLinkedWeb V) :
    trailVertSet (stepWeb M).P ∪ stepWn M = trailVertSet M.P :=
  Set.union_sdiff_cancel (trailVertSet_stepWeb_subset M)

private lemma mem_trailArcSet_stepWeb_of_arc_of_snd_mem {M : PartiallyLinkedWeb V}
    {P : Trail V} (hP : P ∈ M.P) {a b : V} (hab : (a, b) ∈ P.arcSet)
    (hb : b ∈ trailVertSet (stepWeb M).P) :
    (a, b) ∈ trailArcSet (stepWeb M).P := by
  have hbP : b ∈ P.vertSet := (Trail.vertSet_of_mem_arcSet hab).2
  rcases mem_trailVertSet_iff.mp hb with ⟨Q, hQ, hbQ⟩
  rcases (mem_stepWeb_P_iff M).mp hQ with ⟨P', hP', hne', rfl⟩
  have hPeq : P' = P := by
    by_contra hneP
    exact Set.disjoint_left.mp (M.isPartialLinkage.2 hP' hP hneP)
      (Trail.vertSet_initialSegmentTo_subset _ _ _ hbQ) hbP
  subst hPeq
  rw [Trail.mem_vertSet_iff, Trail.initialSegmentTo_def, Trail.verts_prefixUpTo,
    List.mem_take_iff_getElem] at hbQ
  obtain ⟨r, hr, hrb⟩ := hbQ
  have hk_lt : P'.firstIndexIn (stepWeb M).B hne' < P'.verts.length :=
    P'.firstIndexIn_lt (stepWeb M).B hne'
  have hle_k : r ≤ P'.firstIndexIn (stepWeb M).B hne' := by omega
  rw [Trail.mem_arcSet_iff, Trail.arcList_def] at hab
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hab
  rw [List.length_zip, List.length_tail] at hj
  have hzip : (P'.verts.zip P'.verts.tail)[j] =
      (P'.verts[j]'(by omega), P'.verts.tail[j]'(by rw [List.length_tail]; omega)) :=
    List.getElem_zip
  rw [hzip, List.getElem_tail] at hje
  have hP_xy := isXYPath_iff.mp (M.isPartialLinkage.1 P' hP')
  have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
  have hj1_eq_r : j + 1 = r := by
    have hp : P'.verts[j + 1]'(by omega) = P'.verts[r]'(by omega) :=
      (Prod.ext_iff.mp hje).2.trans hrb.symm
    have hfin : (⟨j + 1, by omega⟩ : Fin P'.verts.length) = ⟨r, by omega⟩ := hinj hp
    exact congrArg Fin.val hfin
  refine mem_trailArcSet_iff.mpr ⟨P'.initialSegmentTo (stepWeb M).B hne',
    (mem_stepWeb_P_iff M).mpr ⟨P', hP', hne', rfl⟩, ?_⟩
  rw [Trail.mem_arcSet_iff, Trail.arcList_def, Trail.initialSegmentTo_def,
    Trail.verts_prefixUpTo]
  have hlen_t : j < ((P'.verts.take (P'.firstIndexIn (stepWeb M).B hne' + 1)).zip
      (P'.verts.take (P'.firstIndexIn (stepWeb M).B hne' + 1)).tail).length := by
    rw [List.length_zip, List.length_tail, List.length_take]; omega
  have hzip_t : ((P'.verts.take (P'.firstIndexIn (stepWeb M).B hne' + 1)).zip
      (P'.verts.take (P'.firstIndexIn (stepWeb M).B hne' + 1)).tail)[j] =
      ((P'.verts.take (P'.firstIndexIn (stepWeb M).B hne' + 1))[j]'(by
          rw [List.length_take]; omega),
        (P'.verts.take (P'.firstIndexIn (stepWeb M).B hne' + 1)).tail[j]'(by
          rw [List.length_tail, List.length_take]; omega)) := List.getElem_zip
  have hpair : (P'.verts[j], P'.verts[j + 1]) = (a, b) :=
    Prod.ext (Prod.ext_iff.mp hje).1 (Prod.ext_iff.mp hje).2
  have hmem := List.getElem_mem hlen_t
  rw [hzip_t, List.getElem_tail, List.getElem_take, List.getElem_take] at hmem
  rwa [← hpair]

/-- Every vertex `u` whose outgoing `(stepWeb M).revDigraph`-arc `(u, v)` is not an
`M.revDigraph`-arc lies in `stepWn M`. -/
theorem src_mem_stepWn_of_revDigraph_stepWeb_not_mem (M : PartiallyLinkedWeb V) {u v : V}
    (hstep : (stepWeb M).revDigraph.Adj u v) (hnot : ¬ M.revDigraph.Adj u v) :
    u ∈ stepWn M := by
  rcases hstep with ⟨⟨hadj, huNin⟩, hnotArc'⟩ | hback'
  · have harcP : (u, v) ∈ trailArcSet M.P := by
      by_contra hnotArc
      exact hnot (Or.inl ⟨hadj, hnotArc⟩)
    rcases mem_trailArcSet_iff.mp harcP with ⟨P, hP, huvP⟩
    have huP : u ∈ P.vertSet := (Trail.vertSet_of_mem_arcSet huvP).1
    refine ⟨mem_trailVertSet_iff.mpr ⟨P, hP, huP⟩, fun huP' ↦ ?_⟩
    rcases mem_trailVertSet_iff.mp huP' with ⟨Q, hQ, huQ⟩
    rcases (mem_stepWeb_P_iff M).mp hQ with ⟨P', hP', hne', rfl⟩
    have hPeq : P' = P := by
      by_contra hneP
      exact Set.disjoint_left.mp (M.isPartialLinkage.2 hP' hP hneP)
        (Trail.vertSet_initialSegmentTo_subset _ _ _ huQ) huP
    subst hPeq
    set B' := (stepWeb M).B
    have hu_in : u ∈ (P'.initialSegmentTo B' hne').vertSet := huQ
    rw [Trail.mem_vertSet_iff, Trail.initialSegmentTo_def, Trail.verts_prefixUpTo,
      List.mem_take_iff_getElem] at hu_in
    obtain ⟨i, hi, hiu⟩ := hu_in
    have hk_lt : P'.firstIndexIn B' hne' < P'.verts.length := P'.firstIndexIn_lt B' hne'
    have hle_k : i ≤ P'.firstIndexIn B' hne' := by omega
    rcases hle_k.eq_or_lt with rfl | hik
    · have huB' : u ∈ B' := hiu ▸ P'.verts_firstIndexIn_mem B' hne'
      exact (stepWeb M).no_out_B huB' ⟨hadj, huNin⟩
    · have hvP' : v ∈ trailVertSet (stepWeb M).P := by
        rw [Trail.mem_arcSet_iff, Trail.arcList_def] at huvP
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp huvP
        rw [List.length_zip, List.length_tail] at hj
        have hzip : (P'.verts.zip P'.verts.tail)[j] =
            (P'.verts[j]'(by omega), P'.verts.tail[j]'(by rw [List.length_tail]; omega)) :=
          List.getElem_zip
        rw [hzip, List.getElem_tail] at hje
        have hP_xy := isXYPath_iff.mp (M.isPartialLinkage.1 P' hP')
        have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
        have hji : j = i := by
          have hp : P'.verts[j]'(by omega) = P'.verts[i]'(by omega) :=
            (Prod.ext_iff.mp hje).1.trans hiu.symm
          exact congrArg Fin.val (hinj hp : (⟨j, by omega⟩ : Fin P'.verts.length) = ⟨i, by omega⟩)
        subst hji
        refine mem_trailVertSet_iff.mpr ⟨P'.initialSegmentTo B' hne',
          (mem_stepWeb_P_iff M).mpr ⟨P', hP', hne', rfl⟩, ?_⟩
        rw [Trail.mem_vertSet_iff, Trail.initialSegmentTo_def, Trail.verts_prefixUpTo,
          List.mem_take_iff_getElem]
        exact ⟨j + 1, by omega, (Prod.ext_iff.mp hje).2⟩
      exact hnotArc' (mem_trailArcSet_stepWeb_of_arc_of_snd_mem hP huvP hvP')
  · exact (hnot (Or.inr (trailArcSet_stepWeb_subset M hback'))).elim

/-- Every vertex `u` whose outgoing `M.revDigraph`-arc `(u, v)` is not a
`(stepWeb M).revDigraph`-arc lies in `stepWn M ∪ strictInNeigh M.D M.unpopularSet`. -/
theorem src_mem_stepWn_union_strictInNeigh_of_revDigraph_not_stepWeb (M : PartiallyLinkedWeb V)
    {u v : V} (hM : M.revDigraph.Adj u v) (hnot : ¬ (stepWeb M).revDigraph.Adj u v) :
    u ∈ stepWn M ∪ strictInNeigh M.D M.unpopularSet := by
  by_cases huNin : u ∈ strictInNeigh M.D M.unpopularSet
  · exact Or.inr huNin
  · left
    rcases hM with ⟨hadj, hnotArc⟩ | hback
    · have harc' : (u, v) ∈ trailArcSet (stepWeb M).P := by
        by_contra hnotArc'
        exact hnot (Or.inl ⟨⟨hadj, huNin⟩, hnotArc'⟩)
      exact (hnotArc (trailArcSet_stepWeb_subset M harc')).elim
    · have hnotBack' : (v, u) ∉ trailArcSet (stepWeb M).P := fun h ↦ hnot (Or.inr h)
      rcases mem_trailArcSet_iff.mp hback with ⟨P, hP, hvuP⟩
      have huP : u ∈ P.vertSet := (Trail.vertSet_of_mem_arcSet hvuP).2
      exact ⟨mem_trailVertSet_iff.mpr ⟨P, hP, huP⟩,
        fun huP' ↦ hnotBack' (mem_trailArcSet_stepWeb_of_arc_of_snd_mem hP hvuP huP')⟩

/-- Single-step forward preservation (`lem: remains alternating trail`, part 1): every
`M`-alternating trail `T` satisfying
`T.vertSet ∩ (stepWn M ∪ strictInNeigh M.D M.unpopularSet) ⊆ {T.terVert}` is a
`(stepWeb M)`-alternating trail. -/
theorem isAlternatingTrail_stepWeb_of_mem_subset {M : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail M T)
    (hsub : T.vertSet ∩ (stepWn M ∪ strictInNeigh M.D M.unpopularSet) ⊆ {T.terVert}) :
    IsAlternatingTrail (stepWeb M) T := by
  rw [isAlternatingTrail_iff]
  have htr : IsTrail (stepWeb M).revDigraph T := by
    refine ⟨?_, hT.isTrail.2⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    have hadjM : M.revDigraph.Adj T.verts[i] T.verts[i + 1] :=
      List.isChain_iff_getElem.mp hT.isTrail.1 i hi
    by_contra hnot
    have hmem := src_mem_stepWn_union_strictInNeigh_of_revDigraph_not_stepWeb M hadjM hnot
    have hter := hsub ⟨Trail.mem_vertSet_iff.mpr (List.getElem_mem (by omega)), hmem⟩
    rw [Set.mem_singleton_iff] at hter
    exact hT.terVert_not_repeated hi hter
  refine ⟨htr, by simpa using hT.inVert_mem_hatA, ?_, ?_⟩
  · intro i j hi hj hij heq
    have hr := hT.repeatCond i j hi hj hij heq
    refine ⟨?_, hr.2⟩
    rcases (mem_trailVertSet_union_stepWn M).symm.subset hr.1 with hP' | hWn
    · exact hP'
    · have hter := hsub ⟨Trail.mem_vertSet_iff.mpr (List.getElem_mem hi), Or.inl hWn⟩
      rw [Set.mem_singleton_iff] at hter
      exact (hT.terVert_not_repeated (by omega) hter).elim
  · intro i hi0 hi' hvP' hfwd'
    have hadjM_prev : M.revDigraph.Adj T.verts[i - 1] T.verts[i] := by
      have hch := List.isChain_iff_getElem.mp hT.isTrail.1 (i - 1) (by omega)
      simpa [Nat.sub_add_cancel hi0] using hch
    have hfwdM : M.revDigraph.Adj T.verts[i - 1] T.verts[i] ∧ M.D.Adj T.verts[i - 1] T.verts[i] :=
      ⟨hadjM_prev, hfwd'.2.1⟩
    have hbackM := hT.goBackCond i hi0 hi' (trailVertSet_stepWeb_subset M hvP') hfwdM
    have hadj' : (stepWeb M).revDigraph.Adj T.verts[i] T.verts[i + 1] :=
      List.isChain_iff_getElem.mp htr.1 i hi'
    exact ⟨hadj', fun hd ↦ hbackM.2 hd.1⟩

/-- Single-step backward preservation (`lem: remains alternating trail`, part 2): every
`(stepWeb M)`-alternating trail `T` satisfying `T.vertSet ∩ stepWn M ⊆ {T.terVert}` is an
`M`-alternating trail. -/
theorem isAlternatingTrail_of_stepWeb_mem_subset {M : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail (stepWeb M) T)
    (hsub : T.vertSet ∩ stepWn M ⊆ {T.terVert}) :
    IsAlternatingTrail M T := by
  rw [isAlternatingTrail_iff]
  have htr : IsTrail M.revDigraph T := by
    refine ⟨?_, hT.isTrail.2⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    have hadj' : (stepWeb M).revDigraph.Adj T.verts[i] T.verts[i + 1] :=
      List.isChain_iff_getElem.mp hT.isTrail.1 i hi
    by_contra hnot
    have hmem := src_mem_stepWn_of_revDigraph_stepWeb_not_mem M hadj' hnot
    have hter := hsub ⟨Trail.mem_vertSet_iff.mpr (List.getElem_mem (by omega)), hmem⟩
    rw [Set.mem_singleton_iff] at hter
    exact hT.terVert_not_repeated hi hter
  refine ⟨htr, by simpa using hT.inVert_mem_hatA, ?_, ?_⟩
  · intro i j hi hj hij heq
    have hr := hT.repeatCond i j hi hj hij heq
    exact ⟨trailVertSet_stepWeb_subset M hr.1, hr.2⟩
  · intro i hi0 hi' hvP hfwdM
    have hnotWn : T.verts[i] ∉ stepWn M := fun hW ↦
      hT.terVert_not_repeated (by omega)
        (Set.mem_singleton_iff.mp
          (hsub ⟨Trail.mem_vertSet_iff.mpr (List.getElem_mem (by omega)), hW⟩))
    have hvP' : T.verts[i] ∈ trailVertSet (stepWeb M).P := by
      by_contra hnotP'
      exact hnotWn ⟨hvP, hnotP'⟩
    have hadj'_prev : (stepWeb M).revDigraph.Adj T.verts[i - 1] T.verts[i] := by
      have hch := List.isChain_iff_getElem.mp hT.isTrail.1 (i - 1) (by omega)
      simpa [Nat.sub_add_cancel hi0] using hch
    have hfwd' : (stepWeb M).revDigraph.Adj T.verts[i - 1] T.verts[i] ∧
        (stepWeb M).D.Adj T.verts[i - 1] T.verts[i] := by
      refine ⟨hadj'_prev, hfwdM.2, fun huNin ↦ ?_⟩
      rcases hadj'_prev with ⟨⟨_, hn⟩, _⟩ | hback'
      · exact hn huNin
      · exact M.isOriented hfwdM.2 (M.adj_of_mem_trailArcSet (trailArcSet_stepWeb_subset M hback'))
    have hback' := hT.goBackCond i hi0 hi' hvP' hfwd'
    have hbackM : M.revDigraph.Adj T.verts[i] T.verts[i + 1] :=
      List.isChain_iff_getElem.mp htr.1 i hi'
    refine ⟨hbackM, fun hd ↦ ?_⟩
    have hback_arc' := ((stepWeb M).revDigraph_backward_iff _ _).mp hback'
    exact M.isOriented hd (M.adj_of_mem_trailArcSet (trailArcSet_stepWeb_subset M hback_arc'))

end StepConstruction

section Iteration

variable {V : Type u}

/-- The sequence $\mathcal{L}_n = (D_n, A, B_n, \mathcal{P}_n)$ ($n < \omega$) starting from
$\mathcal{L}_0 = L$ and iterating `stepWeb`. -/
noncomputable def iterWeb (L : PartiallyLinkedWeb V) : ℕ → PartiallyLinkedWeb V
  | 0 => L
  | n + 1 => stepWeb (iterWeb L n)

/-- Base case `iterWeb L 0 = L`. -/
@[simp] theorem iterWeb_zero (L : PartiallyLinkedWeb V) : iterWeb L 0 = L := rfl

/-- Step equation `iterWeb L (n + 1) = stepWeb (iterWeb L n)`. -/
@[simp] theorem iterWeb_succ (L : PartiallyLinkedWeb V) (n : ℕ) :
    iterWeb L (n + 1) = stepWeb (iterWeb L n) := rfl

/-- The discarded vertex set $W_n := V(\mathcal{P}_n) \setminus V(\mathcal{P}_{n+1})$. -/
noncomputable def Wn (L : PartiallyLinkedWeb V) (n : ℕ) : Set V :=
  stepWn (iterWeb L n)

/-- Definitional unfolding of `Wn`. -/
lemma Wn_def (L : PartiallyLinkedWeb V) (n : ℕ) :
    Wn L n = trailVertSet (iterWeb L n).P \ trailVertSet (iterWeb L (n + 1)).P := rfl

/-- `(iterWeb L n).A = L.A` for all `n`. -/
@[simp] theorem iterWeb_A (L : PartiallyLinkedWeb V) (n : ℕ) : (iterWeb L n).A = L.A := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [iterWeb_succ, stepWeb_A] using ih

/-- `(iterWeb L n).D ≤ (iterWeb L m).D` whenever `m ≤ n`. -/
theorem iterWeb_D_le_of_le (L : PartiallyLinkedWeb V) {m n : ℕ} (hmn : m ≤ n) :
    (iterWeb L n).D ≤ (iterWeb L m).D := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (stepWeb_D_le _).trans ih

/-- `(iterWeb L n).D ≤ L.D` for all `n`. -/
theorem iterWeb_D_le (L : PartiallyLinkedWeb V) (n : ℕ) : (iterWeb L n).D ≤ L.D :=
  iterWeb_D_le_of_le L (Nat.zero_le n)

/-- `inSet (iterWeb L n).P = inSet L.P` for every `n`
(`arXiv:2410.19583v1`, Section 3.2, `obs: A hat unchanged`). -/
@[simp] theorem iterWeb_inSet (L : PartiallyLinkedWeb V) (n : ℕ) :
    inSet (iterWeb L n).P = inSet L.P := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [iterWeb_succ, stepWeb_inSet] using ih

/-- `(iterWeb L n).hatA = L.hatA` for every `n`
(`arXiv:2410.19583v1`, Section 3.2, `obs: A hat unchanged`). -/
@[simp] theorem iterWeb_hatA (L : PartiallyLinkedWeb V) (n : ℕ) :
    (iterWeb L n).hatA = L.hatA := by
  simp [PartiallyLinkedWeb.hatA_def]

/-- `trailVertSet (iterWeb L n).P ⊆ trailVertSet (iterWeb L m).P` whenever `m ≤ n`. -/
theorem trailVertSet_iterWeb_subset_of_le (L : PartiallyLinkedWeb V) {m n : ℕ} (hmn : m ≤ n) :
    trailVertSet (iterWeb L n).P ⊆ trailVertSet (iterWeb L m).P := by
  induction hmn with
  | refl => exact subset_rfl
  | step _ ih => exact (trailVertSet_stepWeb_subset _).trans ih

/-- `trailArcSet (iterWeb L n).P ⊆ trailArcSet (iterWeb L m).P` whenever `m ≤ n`. -/
theorem trailArcSet_iterWeb_subset_of_le (L : PartiallyLinkedWeb V) {m n : ℕ} (hmn : m ≤ n) :
    trailArcSet (iterWeb L n).P ⊆ trailArcSet (iterWeb L m).P := by
  induction hmn with
  | refl => exact subset_rfl
  | step _ ih => exact (trailArcSet_stepWeb_subset _).trans ih

/-- Every edge of `L.D` missing from `(iterWeb L n).D` has its tail in
`⋃ k ≤ n, (iterWeb L k).B` (in fact in `⋃ k, 1 ≤ k ∧ k ≤ n`, since `N^-_{D_m}(U_m) ⊆ B_{m+1}`). -/
theorem src_mem_biUnion_B_of_D_not_iterWeb (L : PartiallyLinkedWeb V) (n : ℕ) {u v : V}
    (hD : L.D.Adj u v) (hnot : ¬ (iterWeb L n).D.Adj u v) :
    ∃ k ≤ n, u ∈ (iterWeb L k).B := by
  induction n with
  | zero => exact (hnot hD).elim
  | succ n ih =>
    by_cases hDn : (iterWeb L n).D.Adj u v
    · rw [iterWeb_succ, stepWeb_D_adj] at hnot
      have huNin : u ∈ strictInNeigh (iterWeb L n).D (iterWeb L n).unpopularSet := by
        by_contra hn
        exact hnot ⟨hDn, hn⟩
      exact ⟨n + 1, le_rfl, Or.inr huNin⟩
    · obtain ⟨k, hk, hku⟩ := ih hDn
      exact ⟨k, hk.trans (Nat.le_succ n), hku⟩

/-- For every $n < \omega$ and $k \le n$, `(iterWeb L n).B` separates `(iterWeb L k).B` (and in
particular `L.B`) from `L.A` in `L.D` (`arXiv:2410.19583v1`, Section 3.2, `obs: separates n`). -/
theorem iterWeb_separates (L : PartiallyLinkedWeb V) :
    ∀ n : ℕ, ∀ k ≤ n, IsSeparator L.D L.A (iterWeb L k).B (iterWeb L n).B := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hkeq : k = 0 := by omega
    subst hkeq
    intro P hP
    exact ⟨P.terVert, P.terVert_mem_vertSet, (isXYPath_iff.mp hP).2.2.1⟩
  | succ n ih =>
    intro k hk
    by_cases hkn : k = n + 1
    · subst hkn
      intro P hP
      exact ⟨P.terVert, P.terVert_mem_vertSet, (isXYPath_iff.mp hP).2.2.1⟩
    · have hk_le : k ≤ n := by omega
      intro P hP
      have hP_xy := isXYPath_iff.mp hP
      have hex_union : (P.vertSet ∩ ⋃ m ≤ n, (iterWeb L m).B).Nonempty := by
        obtain ⟨x, hxP, hxBn⟩ := ih k hk_le P hP
        exact ⟨x, hxP, Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨le_rfl, hxBn⟩⟩⟩
      let idx := P.firstIndexIn (⋃ m ≤ n, (iterWeb L m).B) hex_union
      have hidx_lt : idx < P.verts.length := P.firstIndexIn_lt _ hex_union
      have hidx_mem := P.verts_firstIndexIn_mem _ hex_union
      rw [Set.mem_iUnion₂] at hidx_mem
      rcases hidx_mem with ⟨m, hm_le, hm_mem⟩
      let P0 := P.prefixUpTo idx
      have hP0_Dn : IsXYPath (iterWeb L n).D L.A (iterWeb L m).B P0 := by
        refine isXYPath_iff.mpr ⟨⟨⟨?_, (hP_xy.1.1.prefixUpTo idx).2⟩,
          hP_xy.1.2.sublist (by simp [P0, Trail.verts_prefixUpTo, List.take_sublist])⟩,
          by simpa [P0] using hP_xy.2.1,
          by simpa [P0, Trail.terVert_prefixUpTo P hidx_lt] using hm_mem, fun x hx ↦ ?_⟩
        · rw [Trail.verts_prefixUpTo, List.isChain_iff_getElem]
          intro i hi
          rw [List.length_take] at hi
          have hi_lt : i < idx := by omega
          have hiP : i + 1 < P.verts.length := by omega
          have hget1 : (P.verts.take (idx + 1))[i]'(by rw [List.length_take]; omega) = P.verts[i] :=
            List.getElem_take
          have hget2 : (P.verts.take (idx + 1))[i + 1]'(by rw [List.length_take]; omega) =
              P.verts[i + 1] := List.getElem_take
          rw [hget1, hget2]
          have hDadj : L.D.Adj P.verts[i] P.verts[i + 1] :=
            List.isChain_iff_getElem.mp hP_xy.1.1.1 i hiP
          by_contra hnotDn
          obtain ⟨j, hj_le, hj_mem⟩ := src_mem_biUnion_B_of_D_not_iterWeb L n hDadj hnotDn
          exact P.verts_notMem_of_lt_firstIndexIn _ hex_union hi_lt
            (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj_le, hj_mem⟩⟩)
        · change x ∈ P0.interiorVerts at hx
          rw [Trail.mem_interiorVerts_iff] at hx
          rcases hx with ⟨i, hi0, hilt, hix⟩
          rw [Trail.verts_prefixUpTo, List.length_take] at hilt
          have hik : i < idx := by omega
          have hget : P0.verts[i] = P.verts[i] := by
            simp [P0, Trail.verts_prefixUpTo, List.getElem_take]
          rw [← hix, hget]
          rintro (hxA | hxBm)
          · exact hP_xy.2.2.2 _ (P.mem_interiorVerts_iff.mpr ⟨i, hi0, by omega, rfl⟩) (Or.inl hxA)
          · exact P.verts_notMem_of_lt_firstIndexIn _ hex_union hik
              (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm_le, hxBm⟩⟩)
      have hsep_Dn_m :
          IsSeparator (iterWeb L n).D L.A (iterWeb L m).B (iterWeb L (n + 1)).B := by
        intro Q hQ
        have hQ_xy := isXYPath_iff.mp hQ
        rcases eq_or_lt_of_le hm_le with rfl | hlt
        · have hQ' : IsXYPath (iterWeb L m).D (iterWeb L m).A (iterWeb L m).B Q := by
            simpa [iterWeb_A] using hQ
          exact stepWeb_isSeparator (iterWeb L m) Q hQ'
        · have hsep_n := ih m hm_le
          have hQ_L : IsXYPath L.D L.A (iterWeb L m).B Q := hQ.mono (iterWeb_D_le L n)
          have hne_Bn : (Q.vertSet ∩ (iterWeb L n).B).Nonempty := hsep_n Q hQ_L
          let Qn := Q.initialSegmentTo (iterWeb L n).B hne_Bn
          have hQn_xy : IsXYPath (iterWeb L n).D (iterWeb L n).A (iterWeb L n).B Qn := by
            rw [iterWeb_A]
            exact hQ_xy.1.initialSegmentTo_isXYPath hQ_xy.2.1 (fun i hi0 hi_len hiA ↦ by
              have hnot_in : Q.verts[i] ∉ L.A := by
                by_cases hlast : i + 1 = Q.verts.length
                · have hch := List.isChain_iff_getElem.mp hQ_xy.1.1.1 (i - 1) (by omega)
                  have hsub : Q.verts[i - 1 + 1]'(by omega) = Q.verts[i] := by
                    congr 1; omega
                  exact fun hA ↦ L.no_in_A hA (iterWeb_D_le L n (hsub ▸ hch))
                · exact fun hA ↦ hQ_xy.2.2.2 _
                    (Q.mem_interiorVerts_iff.mpr ⟨i, hi0, by omega, rfl⟩) (Or.inl hA)
              exact hnot_in hiA) hne_Bn
          obtain ⟨v, hvQn, hvBn1⟩ := stepWeb_isSeparator (iterWeb L n) Qn hQn_xy
          exact ⟨v, Trail.vertSet_initialSegmentTo_subset _ _ _ hvQn, hvBn1⟩
      obtain ⟨v, hvP0, hvBn1⟩ := hsep_Dn_m P0 hP0_Dn
      exact ⟨v, P.vertSet_prefixUpTo_subset idx hvP0, hvBn1⟩

/-- Preservation of alternating trails across one recursion step
(`arXiv:2410.19583v1`, Section 3.2, `lem: remains alternating trail`):
1. Every `(iterWeb L n)`-alternating trail `T` with
   `T.vertSet ∩ (Wn L n ∪ strictInNeigh (iterWeb L n).D (iterWeb L n).unpopularSet) ⊆ {T.terVert}`
   is an `(iterWeb L (n + 1))`-alternating trail.
2. Every `(iterWeb L (n + 1))`-alternating trail `T` with `T.vertSet ∩ Wn L n ⊆ {T.terVert}`
   is an `(iterWeb L n)`-alternating trail. -/
theorem iterWeb_remains_alternatingTrail (L : PartiallyLinkedWeb V) (n : ℕ) :
    (∀ T : Trail V, IsAlternatingTrail (iterWeb L n) T →
      T.vertSet ∩ (Wn L n ∪ strictInNeigh (iterWeb L n).D (iterWeb L n).unpopularSet) ⊆
        {T.terVert} →
      IsAlternatingTrail (iterWeb L (n + 1)) T) ∧
    (∀ T : Trail V, IsAlternatingTrail (iterWeb L (n + 1)) T →
      T.vertSet ∩ Wn L n ⊆ {T.terVert} →
      IsAlternatingTrail (iterWeb L n) T) :=
  ⟨fun _ hT hsub ↦ isAlternatingTrail_stepWeb_of_mem_subset hT hsub,
    fun _ hT hsub ↦ isAlternatingTrail_of_stepWeb_mem_subset hT hsub⟩

end Iteration

section KeyLemmaAndCorollaries

variable {V : Type u}

/-- The repaired truncation condition for `stepWeb M`: a vertex `v` at index `i` of a trail `T`
triggers termination if `v ∈ stepWn M`, or if `v ∈ strictInNeigh M.D M.unpopularSet` and `T`
can legally step forward from `v` (i.e., `i = 0`, or `v ∉ trailVertSet M.P`, or the incoming
edge at `i` is a backward edge `¬ M.D.Adj T.verts[i - 1] v`). -/
def stopPred (M : PartiallyLinkedWeb V) (T : Trail V) (i : ℕ) : Prop :=
  ∃ hi : i < T.verts.length,
    T.verts[i] ∈ stepWn M ∨
      (T.verts[i] ∈ strictInNeigh M.D M.unpopularSet ∧
        (i = 0 ∨ T.verts[i] ∉ trailVertSet M.P ∨
          ¬ M.D.Adj T.verts[i - 1] T.verts[i]))

/-- If an `M`-augmenting trail `T` whose terminal vertex is not in `M.unpopularSet` fails to
be `(stepWeb M)`-augmenting, then `stopPred M T` holds at some index `i`. -/
lemma exists_stopPred_of_not_augmenting_stepWeb {M : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAugmentingTrail M T) (hnot : ¬ IsAugmentingTrail (stepWeb M) T)
    (hter_notU : T.terVert ∉ M.unpopularSet) :
    ∃ i : ℕ, stopPred M T i := by
  classical
  by_contra hnone
  push Not at hnone
  have hno_step : ∀ i : ℕ, ¬ stopPred M T i := hnone
  have hno_Wn : ∀ v ∈ T.vertSet, v ∉ stepWn M := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, hiv⟩
    intro hvW
    exact hno_step i ⟨hi, Or.inl (hiv.symm ▸ hvW)⟩
  have htr' : IsTrail (stepWeb M).revDigraph T := by
    refine ⟨?_, hT.1.isTrail.2⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi_len : i < T.verts.length := by omega
    have hadjM : M.revDigraph.Adj T.verts[i] T.verts[i + 1] :=
      List.isChain_iff_getElem.mp hT.1.isTrail.1 i hi
    by_cases hNin : T.verts[i] ∈ strictInNeigh M.D M.unpopularSet
    · have hnotStop := hno_step i
      simp only [stopPred, not_exists] at hnotStop
      have hcond : ¬ (T.verts[i] ∈ stepWn M ∨
          (T.verts[i] ∈ strictInNeigh M.D M.unpopularSet ∧
            (i = 0 ∨ T.verts[i] ∉ trailVertSet M.P ∨
              ¬ M.D.Adj T.verts[i - 1] T.verts[i]))) := hnotStop hi_len
      simp only [not_or, not_and, not_not] at hcond
      have hsub := hcond.2 hNin
      have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hsub.1 h0
      have hvP : T.verts[i] ∈ trailVertSet M.P := hsub.2.1
      have hD : M.D.Adj T.verts[i - 1] T.verts[i] := hsub.2.2
      have hadjM_prev : M.revDigraph.Adj T.verts[i - 1] T.verts[i] := by
        have hch := List.isChain_iff_getElem.mp hT.1.isTrail.1 (i - 1) (by omega)
        simpa [Nat.sub_add_cancel hi0] using hch
      have hbackM := hT.1.goBackCond i hi0 hi hvP ⟨hadjM_prev, hD⟩
      have hbackArc : (T.verts[i + 1], T.verts[i]) ∈ trailArcSet M.P :=
        (M.revDigraph_backward_iff _ _).mp hbackM
      rcases mem_trailArcSet_iff.mp hbackArc with ⟨P, hP, harc⟩
      have hmemP : T.verts[i] ∈ P.vertSet := (Trail.vertSet_of_mem_arcSet harc).2
      have hnotWn : T.verts[i] ∉ stepWn M :=
        hno_Wn _ (Trail.mem_vertSet_iff.mpr (List.getElem_mem hi_len))
      have hvP' : T.verts[i] ∈ trailVertSet (stepWeb M).P := by
        by_contra hnotP'
        exact hnotWn ⟨mem_trailVertSet_iff.mpr ⟨P, hP, hmemP⟩, hnotP'⟩
      exact Or.inr (mem_trailArcSet_stepWeb_of_arc_of_snd_mem hP harc hvP')
    · by_contra hnot'
      exact hno_Wn T.verts[i] (Trail.mem_vertSet_iff.mpr (List.getElem_mem hi_len))
        ((src_mem_stepWn_union_strictInNeigh_of_revDigraph_not_stepWeb M hadjM hnot').resolve_right
          hNin)
  have hrep' : AltRepeatCond (stepWeb M) T := by
    intro i j hi hj hij heq
    have hr := hT.1.repeatCond i j hi hj hij heq
    refine ⟨?_, hr.2⟩
    rcases (mem_trailVertSet_union_stepWn M).symm.subset hr.1 with hP' | hW
    · exact hP'
    · exact (hno_Wn _ (Trail.mem_vertSet_iff.mpr (List.getElem_mem hi)) hW).elim
  have hback' : AltGoBackCond (stepWeb M) T := by
    intro i hi0 hi' hvP' hfwd'
    have hfwdM :
        M.revDigraph.Adj T.verts[i - 1] T.verts[i] ∧ M.D.Adj T.verts[i - 1] T.verts[i] := by
      have hadjM_prev : M.revDigraph.Adj T.verts[i - 1] T.verts[i] := by
        have hch := List.isChain_iff_getElem.mp hT.1.isTrail.1 (i - 1) (by omega)
        simpa [Nat.sub_add_cancel hi0] using hch
      exact ⟨hadjM_prev, hfwd'.2.1⟩
    have hbackM := hT.1.goBackCond i hi0 hi' (trailVertSet_stepWeb_subset M hvP') hfwdM
    have hadj' : (stepWeb M).revDigraph.Adj T.verts[i] T.verts[i + 1] :=
      List.isChain_iff_getElem.mp htr'.1 i hi'
    exact ⟨hadj', fun hd ↦ hbackM.2 hd.1⟩
  have hter' : T.terVert ∈ (stepWeb M).hatB := by
    refine ⟨Or.inl ⟨hT.2.1, fun ⟨hU, _⟩ ↦ hter_notU hU⟩, fun hterP' ↦ ?_⟩
    rcases mem_terSet_iff.mp hterP' with ⟨Q, hQ, hQter⟩
    exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet hT.2
      (trailVertSet_stepWeb_subset M
        (mem_trailVertSet_iff.mpr ⟨Q, hQ, hQter ▸ Q.terVert_mem_vertSet⟩))
  exact hnot ⟨isAlternatingTrail_iff.mpr ⟨htr', by simpa using hT.1.inVert_mem_hatA, hrep', hback'⟩,
    hter'⟩

/-- If an `M`-alternating trail `T` terminates in `strictInNeigh M.D M.unpopularSet` and can
step forward out of `T.terVert`, then it extends by one forward arc to an `M`-augmenting trail
terminating in `M.unpopularSet`. -/
lemma forward_extend_to_Un {M : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail M T) (hu : T.terVert ∈ strictInNeigh M.D M.unpopularSet)
    (hnot : T.IsTrivial ∨ T.terVert ∉ trailVertSet M.P ∨
      ¬ M.D.Adj T.verts[T.verts.length - 2] T.terVert) :
    ∃ w ∈ M.unpopularSet, IsAugmentingTrail M (T.snoc w) ∧ (T.snoc w).terVert = w := by
  obtain ⟨hnot_in, w, hwU, hadj⟩ := hu
  have hw_not_T : w ∉ T.vertSet := fun hwT ↦ by
    rcases List.mem_iff_getElem.mp hwT with ⟨i, hi, hiw⟩
    by_cases hilast : i + 1 < T.verts.length
    · exact hT.notMem_hatB_of_lt_last hilast (hiw ▸ M.unpopularSet_subset_hatB hwU)
    · have heq : T.verts.length - 1 = i := by omega
      have hter_w : T.terVert = w := by
        rw [Trail.terVert_eq_getLast_idx]
        calc T.verts[T.verts.length - 1] = T.verts[i] := by congr 1
          _ = w := hiw
      exact hnot_in (hter_w ▸ hwU)
  refine ⟨w, hwU, ⟨?_, by rw [Trail.terVert_snoc]; exact M.unpopularSet_subset_hatB hwU⟩,
    Trail.terVert_snoc T w⟩
  by_cases htriv : T.IsTrivial
  · rw [isAlternatingTrail_iff]
    have hlen1 : T.verts.length = 1 := by rwa [Trail.isTrivial_def] at htriv
    have hlen_s : (T.snoc w).verts.length = 2 := by
      rw [Trail.verts_snoc, List.length_append, List.length_singleton, hlen1]
    have hnot_arc : (T.terVert, w) ∉ trailArcSet M.P := by
      intro harc
      rcases mem_trailArcSet_iff.mp harc with ⟨P, hP, harcP⟩
      exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet
        (M.unpopularSet_subset_hatB hwU)
        (mem_trailVertSet_iff.mpr ⟨P, hP, (Trail.vertSet_of_mem_arcSet harcP).2⟩)
    refine ⟨hT.isTrail.snoc (Or.inl ⟨hadj, hnot_arc⟩) ?_,
      by simpa using hT.inVert_mem_hatA, ?_, ?_⟩
    · intro harc
      exact hw_not_T (Trail.vertSet_of_mem_arcSet harc).2
    · intro i j hi hj hij heq
      rw [hlen_s] at hi hj
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0 hj1
      have h0 : (T.snoc w).verts[0] = T.inVert := by
        simp [Trail.verts_snoc, Trail.inVert_eq_verts_zero]
      have h1 : (T.snoc w).verts[1] = w := by
        simp [Trail.verts_snoc, hlen1]
      rw [h0, h1] at heq
      exact (hw_not_T (heq ▸ T.inVert_mem_vertSet)).elim
    · intro i hi0 hi'
      rw [hlen_s] at hi'
      omega
  · refine IsAlternatingTrail.snoc_forward hT hw_not_T ?_ hadj ?_
    · intro hvP
      have hpos : 0 < T.verts.length - 1 := by
        have := T.verts_pos_length
        have hne1 : T.verts.length ≠ 1 := fun h ↦ htriv (by rw [Trail.isTrivial_def]; exact h)
        omega
      refine ⟨hpos, ?_⟩
      rcases hnot with htr | hnP | hnoD
      · exact (htriv htr).elim
      · exact (hnP hvP).elim
      · have heq : T.verts.length - 1 - 1 = T.verts.length - 2 := by omega
        simpa only [heq, Trail.terVert_eq_getLast_idx] using hnoD
    · intro harc
      rcases mem_trailArcSet_iff.mp harc with ⟨P, hP, harcP⟩
      exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet
        (M.unpopularSet_subset_hatB hwU)
        (mem_trailVertSet_iff.mpr ⟨P, hP, (Trail.vertSet_of_mem_arcSet harcP).2⟩)

/-- Truncating an `M`-alternating trail `T` at an index `r` whose vertex was not visited
strictly earlier preserves `IsAlternatingTrail M`. -/
lemma isAlternatingTrail_prefixUpTo_of_fresh {M : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail M T) {r : ℕ} (hr : r < T.verts.length)
    (hfresh : ∀ i : ℕ, (hi : i < r) → T.verts[i]'(hi.trans hr) ≠ T.verts[r]) :
    IsAlternatingTrail M (T.prefixUpTo r) := by
  rw [isAlternatingTrail_iff]
  have hlen : (T.prefixUpTo r).verts.length = r + 1 := by
    rw [Trail.verts_prefixUpTo, List.length_take]; omega
  refine ⟨hT.isTrail.prefixUpTo r, by simpa using hT.inVert_mem_hatA, ?_, ?_⟩
  · intro i j hi hj hij heq
    rw [hlen] at hi hj
    have hgi : (T.prefixUpTo r).verts[i]'(by omega) = T.verts[i]'(by omega) := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    have hgj : (T.prefixUpTo r).verts[j]'(by omega) = T.verts[j]'(by omega) := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    rw [hgi, hgj] at heq
    have hjr : j < r := by
      by_contra hge
      have hjr_eq : j = r := by omega
      subst hjr_eq
      exact hfresh i hij heq
    refine ⟨?_, by rw [hlen]; omega⟩
    rw [hgi]
    exact (hT.repeatCond i j (by omega) (by omega) hij heq).1
  · intro i hi0 hi' hvP hfwd
    rw [hlen] at hi'
    have hgim1 : (T.prefixUpTo r).verts[i - 1] = T.verts[i - 1] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    have hgi : (T.prefixUpTo r).verts[i] = T.verts[i] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    have hgip1 : (T.prefixUpTo r).verts[i + 1] = T.verts[i + 1] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    rw [hgim1, hgi] at hfwd
    rw [hgi] at hvP
    rw [hgi, hgip1]
    exact hT.goBackCond i hi0 (by omega) hvP hfwd

/-- Truncating an `M`-alternating trail `T` at a strict non-terminal index `r` where `T` can
legally step forward to `M.unpopularSet` and appending that neighbor yields an `M`-augmenting
trail even if `T.verts[r] ∈ trailVertSet M.P` already appeared earlier in `T`. -/
lemma isAugmentingTrail_prefixUpTo_snoc_forward {M : PartiallyLinkedWeb V} {T : Trail V}
    (hT : IsAlternatingTrail M T) {r : ℕ} (hr : r + 1 < T.verts.length)
    (hu : T.verts[r] ∈ strictInNeigh M.D M.unpopularSet)
    (hnot : r = 0 ∨ T.verts[r] ∉ trailVertSet M.P ∨ ¬ M.D.Adj T.verts[r - 1] T.verts[r]) :
    ∃ w ∈ M.unpopularSet, IsAugmentingTrail M ((T.prefixUpTo r).snoc w) ∧
      ((T.prefixUpTo r).snoc w).terVert = w := by
  obtain ⟨_, w, hwU, hadj⟩ := hu
  have hw_hatB : w ∈ M.hatB := M.unpopularSet_subset_hatB hwU
  have hw_not_pref : w ∉ (T.prefixUpTo r).vertSet := fun hwP ↦ by
    rw [Trail.mem_vertSet_iff, Trail.verts_prefixUpTo, List.mem_take_iff_getElem] at hwP
    rcases hwP with ⟨i, hi, hiw⟩
    exact hT.notMem_hatB_of_lt_last (by omega : i + 1 < T.verts.length) (hiw ▸ hw_hatB)
  have htr_pref := hT.isTrail.prefixUpTo r
  have hadj_pref : M.revDigraph.Adj (T.prefixUpTo r).terVert w := by
    rw [Trail.terVert_prefixUpTo T (by omega)]
    refine Or.inl ⟨hadj, fun harc ↦ ?_⟩
    rcases mem_trailArcSet_iff.mp harc with ⟨P, hP, harcP⟩
    exact Set.disjoint_left.mp M.disjoint_hatB_trailVertSet hw_hatB
      (mem_trailVertSet_iff.mpr ⟨P, hP, (Trail.vertSet_of_mem_arcSet harcP).2⟩)
  have hfresh_arc : ((T.prefixUpTo r).terVert, w) ∉ (T.prefixUpTo r).arcSet := fun harc ↦
    hw_not_pref (Trail.vertSet_of_mem_arcSet harc).2
  have hlen_p : (T.prefixUpTo r).verts.length = r + 1 := by
    rw [Trail.verts_prefixUpTo, List.length_take]; omega
  have hlen_s : ((T.prefixUpTo r).snoc w).verts.length = r + 2 := by
    rw [Trail.verts_snoc, List.length_append, List.length_singleton, hlen_p]
  have hget : ∀ (k : ℕ) (hk : k ≤ r),
      ((T.prefixUpTo r).snoc w).verts[k]'(by rw [hlen_s]; omega) =
        T.verts[k]'(by omega) := fun k hk ↦ by
    have hk_p : k < (T.prefixUpTo r).verts.length := by rw [hlen_p]; omega
    calc ((T.prefixUpTo r).snoc w).verts[k]'(by rw [hlen_s]; omega)
        = (T.prefixUpTo r).verts[k]'hk_p := by
          simp only [Trail.verts_snoc]
          exact List.getElem_append_left hk_p
      _ = T.verts[k]'(by omega) := by
          simp [Trail.verts_prefixUpTo, List.getElem_take]
  refine ⟨w, hwU, ⟨isAlternatingTrail_iff.mpr ⟨htr_pref.snoc hadj_pref hfresh_arc,
    by simpa using hT.inVert_mem_hatA, ?_, ?_⟩, ?_⟩, Trail.terVert_snoc _ w⟩
  · intro i j hi hj hij heq
    rw [hlen_s] at hi hj
    have hj_last : j < r + 1 := by
      by_contra hge
      have hjeq : j = r + 1 := by omega
      subst hjeq
      have hgw : ((T.prefixUpTo r).snoc w).verts[r + 1]'(by rw [hlen_s]; omega) = w := by
        have hlen_take : (T.verts.take (r + 1)).length = r + 1 := by
          rw [List.length_take]; omega
        simp [Trail.verts_snoc, Trail.verts_prefixUpTo, hlen_take]
      have hgi := hget i (by omega)
      rw [hgi, hgw] at heq
      exact hw_not_pref (heq ▸ Trail.mem_vertSet_iff.mpr
        (by rw [Trail.verts_prefixUpTo, List.mem_take_iff_getElem]
            exact ⟨i, by omega, rfl⟩))
    have hgi := hget i (by omega)
    have hgj := hget j (by omega)
    rw [hgi, hgj] at heq
    refine ⟨?_, by rw [hlen_s]; omega⟩
    rw [hgi]
    exact (hT.repeatCond i j (by omega) (by omega) hij heq).1
  · intro i hi0 hi' hvP hfwd
    rw [hlen_s] at hi'
    by_cases hir : i = r
    · subst hir
      have hgi := hget i le_rfl
      have hgim1 := hget (i - 1) (by omega)
      rw [hgi] at hvP
      rw [hgim1, hgi] at hfwd
      exfalso
      rcases hnot with rfl | hnP | hnoD
      · exact Nat.lt_irrefl 0 hi0
      · exact hnP hvP
      · exact hnoD hfwd.2
    · have hir_lt : i < r := by omega
      have hgim1 := hget (i - 1) (by omega)
      have hgi := hget i (by omega)
      have hgip1 := hget (i + 1) (by omega)
      rw [hgim1, hgi] at hfwd
      rw [hgi] at hvP
      rw [hgi, hgip1]
      exact hT.goBackCond i hi0 (by omega) hvP hfwd
  · rw [Trail.terVert_snoc]
    exact hw_hatB

private lemma no_lot_trail_to_Un_aux {M : PartiallyLinkedWeb V} {κ : Cardinal.{u}}
    (hκ : κ = #↥M.hatA) (hreg : κ.IsRegular)
    (hno_aug : ¬ ∃ 𝒯 : Set (Trail V), #↥𝒯 = κ ∧ AreDisjoint 𝒯 ∧ ∀ T ∈ 𝒯, IsAugmentingTrail M T)
    (𝒯 : Set (Trail V)) (hcard : #↥𝒯 = κ) (haug : ∀ T ∈ 𝒯, IsAugmentingTrail M T)
    (hter : terSet 𝒯 ⊆ M.unpopularSet)
    (hpw : 𝒯.Pairwise fun R T ↦ Disjoint R.vertSet T.vertSet ∨
      ∃ v, R.vertSet ∩ T.vertSet = {v} ∧ R.terVert = v ∧ T.terVert = v) :
    False := by
  classical
  let terS := terSet 𝒯
  have hter_lt : #↥terS < κ := by
    by_contra hge
    rw [not_lt] at hge
    let choice : ↥terS → Trail V := fun v ↦ (mem_terSet_iff.mp v.2).choose
    have hchoice_mem : ∀ v : ↥terS, choice v ∈ 𝒯 ∧ (choice v).terVert = v.1 :=
      fun v ↦ (mem_terSet_iff.mp v.2).choose_spec
    let 𝒯0 := Set.range choice
    have h𝒯0_inj : Function.Injective choice := fun u v heq ↦ by
      have hu := (hchoice_mem u).2
      have hv := (hchoice_mem v).2
      exact Subtype.ext (hu.symm.trans (heq ▸ hv))
    have h𝒯0_ge : κ ≤ #↥𝒯0 := by
      have hcard0 := Cardinal.mk_range_eq_of_injective h𝒯0_inj
      simp only [Cardinal.lift_id] at hcard0
      exact hge.trans_eq hcard0.symm
    obtain ⟨𝒯1, h𝒯1_sub, h𝒯1_card⟩ := Cardinal.le_mk_iff_exists_subset.mp h𝒯0_ge
    refine hno_aug ⟨𝒯1, h𝒯1_card, ?_, fun T hT ↦ haug T ?_⟩
    · intro R hR T hT hne
      obtain ⟨u, hu, rfl⟩ := h𝒯1_sub hR
      obtain ⟨v, hv, rfl⟩ := h𝒯1_sub hT
      have huv : u ≠ v := fun h ↦ hne (congrArg choice h)
      rcases hpw (hchoice_mem u).1 (hchoice_mem v).1 hne with hdisj | ⟨w, _, hRu, hTv⟩
      · exact hdisj
      · exfalso
        exact huv (Subtype.ext ((hchoice_mem u).2.symm.trans
          (hRu.trans hTv.symm |>.trans (hchoice_mem v).2)))
    · obtain ⟨u, _, rfl⟩ := h𝒯1_sub hT
      exact (hchoice_mem u).1
  have hf_card : ∃ v ∈ terS, #↥{T ∈ 𝒯 | T.terVert = v} = κ := by
    have hsum : #↥𝒯 ≤ Cardinal.sum fun v : ↥terS ↦ #(↥{T ∈ 𝒯 | T.terVert = v.1}) := by
      have hsub : 𝒯 ⊆ ⋃ v : ↥terS, {T ∈ 𝒯 | T.terVert = v.1} := fun T hT ↦
        Set.mem_iUnion.mpr ⟨⟨T.terVert, ⟨T, hT, rfl⟩⟩, hT, rfl⟩
      exact (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_iUnion_le_sum_mk
    rw [hcard] at hsum
    by_contra hno
    push Not at hno
    have hlt : ∀ v : ↥terS, #(↥{T ∈ 𝒯 | T.terVert = v.1}) < κ := fun v ↦
      lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq hcard)
        (hno v.1 v.2)
    have hsum_lt := Cardinal.sum_lt_of_isRegular hreg hter_lt hlt
    exact hsum_lt.not_ge hsum
  rcases hf_card with ⟨v, hv_ter, hv_card⟩
  have hvU : v ∈ M.unpopularSet := hter hv_ter
  refine hvU.2 ⟨hvU.1, {T ∈ 𝒯 | T.terVert = v}, hκ ▸ hv_card, fun T hT ↦ haug T hT.1,
    fun T hT ↦ hT.2, ?_⟩
  intro R hR T hT hne
  rcases hpw hR.1 hT.1 hne with hdisj | ⟨w, hinter, hRw, _⟩
  · exfalso
    exact Set.disjoint_left.mp hdisj (hR.2 ▸ R.terVert_mem_vertSet)
      (hT.2 ▸ T.terVert_mem_vertSet)
  · rwa [← hR.2, hRw]

/-- Single-step contradiction (`arXiv:2410.19583v1`, Section 3.2, `clm: no lot trail to Un`):
if `κ = #↥M.hatA` is regular and `M` has no `κ`-sized disjoint set of augmenting trails, then
there is no `κ`-sized family `𝒯` of `M`-augmenting trails terminating in `M.unpopularSet` whose
members are pairwise disjoint except possibly at a common terminal vertex. -/
theorem no_lot_trail_to_Un (M : PartiallyLinkedWeb V) {κ : Cardinal.{u}}
    (hκ : κ = #↥M.hatA) (hreg : κ.IsRegular)
    (hno_aug : ¬ ∃ 𝒯 : Set (Trail V), #↥𝒯 = κ ∧ AreDisjoint 𝒯 ∧ ∀ T ∈ 𝒯, IsAugmentingTrail M T)
    (𝒯 : Set (Trail V)) (hcard : #↥𝒯 = κ) (haug : ∀ T ∈ 𝒯, IsAugmentingTrail M T)
    (hter : terSet 𝒯 ⊆ M.unpopularSet)
    (hpw : 𝒯.Pairwise fun R T ↦ Disjoint R.vertSet T.vertSet ∨
      ∃ v, R.vertSet ∩ T.vertSet = {v} ∧ R.terVert = v ∧ T.terVert = v) :
    False :=
  no_lot_trail_to_Un_aux hκ hreg hno_aug 𝒯 hcard haug hter hpw

end KeyLemmaAndCorollaries

end Papers.arxiv_2410_19583
