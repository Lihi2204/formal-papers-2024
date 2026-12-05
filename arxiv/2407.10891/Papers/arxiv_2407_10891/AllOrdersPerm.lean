module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10891.Combinatorics
public import Papers.arxiv_2407_10891.FacetPasting

/-!
# All-Orders Permutahedral Coherence, Low-Dimensional Extraction, and Witnesses

Formalizes the all-orders permutahedral coherence structure `InfinitelyCoherentComm` of
Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`), building on `FacetPasting.lean`:

1. `InfinitelyCoherentComm X μ` and its explicit low-dimensional extractions `toPerm1` and
   `toPerm2` connecting to the `MooreCubePath`/`MoorePathP` hierarchy.
2. Two genuine all-orders witnesses across all dimensions `n : ℕ`:
   `commInfinitelyCoherentComm` for any `[TopologicalSpace X] [CommSemigroup X] [ContinuousMul X]`,
   and `leftProjInfinitelyCoherentComm` for the non-commutative strictly associative semigroup
   `(ℝ, leftProjMul)`.

The semi-simplicial type `PermSimplex`, coskeletal projection `Perm X μ → coSk X`, and equivalence
between `InfinitelyCoherentComm X μ` and semi-simplicial sections live in `PermSST.lean`. All
theorems are proved under standard Lean axioms.

## Main declarations

* `InfinitelyCoherentComm`, `cube1OfInterval`, `coe_cube1OfInterval`,
  `InfinitelyCoherentComm.toPerm1`, `InfinitelyCoherentComm.toPerm1_apply`,
  `InfinitelyCoherentComm.toPerm2`.
* `commInfinitelyCoherentComm`, `leftProjEval`, `continuous_leftProjEval`,
  `leftProjInfinitelyCoherentComm`, `leftProjInfinitelyCoherentComm_nonconst`.

## Source correspondence

* Prelude (`main.tex`, lines 351–352), Interlude (`main.tex`, lines 568–614), and Part II Finale
  (`main.tex`, lines 752–766): `InfinitelyCoherentComm`, `toPerm1`, `toPerm2`,
  `commInfinitelyCoherentComm`, `leftProjInfinitelyCoherentComm`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

universe u

public noncomputable section

open scoped Topology
open PermFacet

private theorem getElem_map_attach {α β : Type*} (L : List α)
    (f : {x // x ∈ L} → β) (i : ℕ) (hi : i < (L.attach.map f).length) :
    (L.attach.map f)[i] = f ⟨L[i]'(by simpa using hi), List.getElem_mem _⟩ := by
  rw [List.getElem_map, List.getElem_attach]

private theorem sort_orderIsoOfFin_eq {n : ℕ} (B : Finset (Fin (n + 1))) (hB : B.Nonempty) :
    (B.sort (· ≤ ·)) =
      (List.finRange ((B.card - 1) + 1)).map
        (fun m ↦ (B.orderIsoOfFin (by have := hB.card_pos; omega) m).1) := by
  have hcard : B.card = (B.card - 1) + 1 := by have := hB.card_pos; omega
  set e : Fin ((B.card - 1) + 1) ≃o B := B.orderIsoOfFin hcard
  have hperm : (B.sort (· ≤ ·)).Perm
      ((List.finRange ((B.card - 1) + 1)).map fun m ↦ (e m).1) := by
    refine (List.perm_ext_iff_of_nodup (B.sort_nodup (· ≤ ·)) ?_).2 fun x ↦ ?_
    · exact (List.nodup_finRange _).map fun a b hab ↦ e.injective (Subtype.ext hab)
    · simp only [Finset.mem_sort, List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩, fun ⟨m, hm⟩ ↦ hm ▸ (e m).2⟩
  exact hperm.eq_of_pairwise' (B.pairwise_sort (· ≤ ·))
    (by rw [List.pairwise_map]; exact (List.pairwise_lt_finRange _).imp fun h ↦ (e.strictMono h).le)

/-! ### Section 3: `InfinitelyCoherentComm` and Low-Dimensional Extraction -/

/-- **Infinitely coherent homotopy commutativity** of a strictly associative topological
multiplication `μ : X → X → X` (`main.tex`, Prelude line 351 & Part II Finale line 766):
a continuous cube map `simplex n v : C(MooreCube n, X)` for every `n : ℕ` and every `(n + 1)`-tuple
of letters `v : Fin (n + 1) → X`, equal to `v 0` at `n = 0`, and agreeing on every permutahedron
facet `F : PermFacet n` with the strictly associative block product `facetEval`. -/
structure InfinitelyCoherentComm (X : Type u) [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] where
  /-- Continuous `(n + 1)`-permutahedron filler on `MooreCube n` for any `n + 1` letters in `X`. -/
  simplex : ∀ (n : ℕ), (Fin (n + 1) → X) → C(MooreCube n, X)
  /-- Level-0 normalization: `(Perm X μ)₀` evaluates to the single letter `v 0`. -/
  zero_eq : ∀ (v : Fin 1 → X) (p : MooreCube 0), simplex 0 v p = v 0
  /-- Facet coherence equation at every dimension `n`, facet `F : PermFacet n`, and point
  `p ∈ F.closedRegion`. -/
  facet_eq : ∀ {n : ℕ} (F : PermFacet n) (v : Fin (n + 1) → X) (p : MooreCube n)
    (hp : p ∈ F.closedRegion), simplex n v p = facetEval μ simplex F v p hp

/-- Canonical embedding of `t : MooreInterval 1` into `MooreCube 1`. -/
def cube1OfInterval (t : MooreInterval 1) : MooreCube 1 :=
  fun k ↦ MooreInterval.castHomeomorph (by have := k.isLt; omega) t

private theorem continuous_cube1OfInterval : Continuous cube1OfInterval :=
  continuous_pi fun _ ↦ (MooreInterval.castHomeomorph _).continuous

@[simp] theorem coe_cube1OfInterval (t : MooreInterval 1) (k : Fin 1) :
    (cube1OfInterval t k : ℝ) = (t : ℝ) := by
  simp [cube1OfInterval]

section LowDimExtraction

variable {X : Type u} [TopologicalSpace X] {μ : X → X → X} [IsStrictlyAssociativeMul X μ]

private theorem simplex0_cast_eq (H : InfinitelyCoherentComm X μ) {k : ℕ} (hk : k = 0)
    (x : X) (w : Fin (k + 1) → X) (q : MooreCube k) (hw : w ⟨0, by omega⟩ = x) :
    H.simplex k w q = x := by
  subst hk; exact (H.zero_eq w q).trans hw

private theorem simplex1_cast_eq (H : InfinitelyCoherentComm X μ) {k : ℕ} (hk : k = 1)
    (A B : X) (w : Fin (k + 1) → X) (q : MooreCube k) (t : MooreInterval 1)
    (hw : ∀ m : Fin (k + 1), w m = ![A, B] (Fin.cast (by omega) m))
    (hq : ∀ r : Fin k, (q r : ℝ) = (t : ℝ)) :
    H.simplex k w q = H.simplex 1 ![A, B] (cube1OfInterval t) := by
  subst hk
  rw [show w = ![A, B] from funext hw,
    show q = cube1OfInterval t from funext fun r ↦ MooreInterval.ext (by simp [hq r])]

private theorem leftCount_of_compute {n : ℕ} {F : PermFacet n} {L : List (Finset (Fin (n + 1)))}
    (hF : F.1 = L) (j : Fin n) (a : ℕ)
    (h : ((L.take (L.findIdx fun B ↦ decide ((⟨n - 1 - j.val, by omega⟩ : Fin (n + 1)) ∈ B))).map
      fun B ↦ (B.filter ((⟨n - 1 - j.val, by omega⟩ : Fin (n + 1)) ≤ ·)).card).sum = a) :
    F.leftCount j = a := by
  rw [leftCount_def, blockIdx_val, letterOfCoord_def, hF]; exact h

private theorem activeWidth_of_compute {n : ℕ} {F : PermFacet n} {L : List (Finset (Fin (n + 1)))}
    (hF : F.1 = L) (j : Fin n) (w : ℕ)
    (h : ((L.getD (L.findIdx fun B ↦ decide ((⟨n - 1 - j.val, by omega⟩ : Fin (n + 1)) ∈ B))
      ∅).filter ((⟨n - 1 - j.val, by omega⟩ : Fin (n + 1)) ≤ ·)).card - 1 = w) :
    F.activeWidth j = w := by
  rw [activeWidth_def]
  have hget : F.1[F.blockIdx (letterOfCoord n j)] =
      F.1.getD (F.blockIdx (letterOfCoord n j)).val ∅ := by simp [List.getD]
  rw [hget, blockIdx_val, letterOfCoord_def, hF]; exact h

omit [TopologicalSpace X] in
private theorem restrictTuple_singleton {n : ℕ} (v : Fin (n + 1) → X) (a : Fin (n + 1)) :
    restrictTuple v (Finset.singleton_nonempty a) ⟨0, by simp⟩ = v a := by
  rw [restrictTuple_apply]
  let B : Finset (Fin (n + 1)) := {a}
  have hmem := (B.orderIsoOfFin (by simp [B] : B.card = (B.card - 1) + 1) ⟨0, by simp [B]⟩).2
  rw [Finset.mem_singleton.1 hmem]

/-- Extract the level-1 commutation path `Perm1 X μ A B` from an all-orders
`InfinitelyCoherentComm X μ`. -/
def InfinitelyCoherentComm.toPerm1 (H : InfinitelyCoherentComm X μ) (A B : X) :
    Perm1 X μ A B where
  toContinuousMap :=
    ⟨fun t ↦ H.simplex 1 ![A, B] (cube1OfInterval t),
      (H.simplex 1 ![A, B]).continuous.comp continuous_cube1OfInterval⟩
  source_eq := by
    let F : PermFacet 1 := ⟨[{0}, {1}], by decide⟩
    have hp : cube1OfInterval (MooreInterval.zero 1) ∈ F.closedRegion := by
      rw [mem_closedRegion_iff]; intro j; fin_cases j
      have hl : F.leftCount 0 = 0 := leftCount_of_compute rfl 0 0 (by decide)
      have hw : F.activeWidth 0 = 0 := activeWidth_of_compute rfl 0 0 (by decide)
      simp [hl, hw]
    change H.simplex 1 ![A, B] (cube1OfInterval (MooreInterval.zero 1)) = μ A B
    rw [H.facet_eq F ![A, B] _ hp]
    rw [facetEval_def]; dsimp only [F]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
    rw [mulList_pair μ]
    congr 1
    · exact simplex0_cast_eq H (by decide) A _ _ (restrictTuple_singleton ![A, B] 0)
    · exact simplex0_cast_eq H (by decide) B _ _ (restrictTuple_singleton ![A, B] 1)
  target_eq := by
    let F : PermFacet 1 := ⟨[{1}, {0}], by decide⟩
    have hp : cube1OfInterval (MooreInterval.last 1) ∈ F.closedRegion := by
      rw [mem_closedRegion_iff]; intro j; fin_cases j
      have hl : F.leftCount 0 = 1 := leftCount_of_compute rfl 0 1 (by decide)
      have hw : F.activeWidth 0 = 0 := activeWidth_of_compute rfl 0 0 (by decide)
      simp [hl, hw]
    change H.simplex 1 ![A, B] (cube1OfInterval (MooreInterval.last 1)) = μ B A
    rw [H.facet_eq F ![A, B] _ hp]
    rw [facetEval_def]; dsimp only [F]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
    rw [mulList_pair μ]
    congr 1
    · exact simplex0_cast_eq H (by decide) B _ _ (restrictTuple_singleton ![A, B] 1)
    · exact simplex0_cast_eq H (by decide) A _ _ (restrictTuple_singleton ![A, B] 0)

@[simp] theorem InfinitelyCoherentComm.toPerm1_apply (H : InfinitelyCoherentComm X μ) (A B : X)
    (t : MooreInterval 1) :
    H.toPerm1 A B t = H.simplex 1 ![A, B] (cube1OfInterval t) := by
  change H.simplex 1 ![A, B] (cube1OfInterval t) = _
  rfl

private def cube2OfPair (i : MooreInterval 1) (j : MooreInterval 2) : MooreCube 2
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j

private theorem continuous_cube2OfPair :
    Continuous fun p : MooreInterval 1 × MooreInterval 2 ↦ cube2OfPair p.1 p.2 :=
  continuous_pi fun k ↦ by fin_cases k <;> [exact continuous_fst; exact continuous_snd]

private theorem orderIsoOfFin_pair {n : ℕ} {a b : Fin (n + 1)} (hab : a < b) :
    let B : Finset (Fin (n + 1)) := {a, b}
    have hcard : B.card = (B.card - 1) + 1 := by rw [Finset.card_pair hab.ne]
    (B.orderIsoOfFin hcard ⟨0, by omega⟩).1 = a ∧
      (B.orderIsoOfFin hcard ⟨1, by rw [Finset.card_pair hab.ne]; omega⟩).1 = b := by
  intro B hcard
  have hc : B.card = 2 := Finset.card_pair hab.ne
  set e := B.orderIsoOfFin hcard
  have hlt : (e ⟨0, by omega⟩).1 < (e ⟨1, by rw [hc]; omega⟩).1 :=
    e.strictMono (by simp [Fin.lt_def])
  have h0 : (e ⟨0, by omega⟩).1 = a ∨ (e ⟨0, by omega⟩).1 = b :=
    (Finset.mem_insert.1 (e ⟨0, by omega⟩).2).imp id Finset.mem_singleton.1
  have h1 : (e ⟨1, by rw [hc]; omega⟩).1 = a ∨ (e ⟨1, by rw [hc]; omega⟩).1 = b :=
    (Finset.mem_insert.1 (e ⟨1, by rw [hc]; omega⟩).2).imp id Finset.mem_singleton.1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · rw [h0, h1] at hlt; exact (lt_irrefl _ hlt).elim
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt; exact (lt_asymm hab hlt).elim
  · rw [h0, h1] at hlt; exact (lt_irrefl _ hlt).elim

private theorem blockCoordIdx_pair_eq {F : PermFacet 2} {a b : Fin 3} (hab : a < b)
    (hB : ({a, b} : Finset (Fin 3)) ∈ F.1) (j₀ : Fin 2)
    (hj₀ : letterOfCoord 2 j₀ = a) :
    F.blockCoordIdx hB ⟨0, by rw [Finset.card_pair hab.ne]; omega⟩ = j₀ := by
  have hlet := F.letterOfCoord_blockCoordIdx hB ⟨0, by rw [Finset.card_pair hab.ne]; omega⟩
  have h0 := (orderIsoOfFin_pair hab).1
  have hloc : letterOfCoord (({a, b} : Finset (Fin 3)).card - 1)
      ⟨0, by rw [Finset.card_pair hab.ne]; omega⟩ =
      ⟨0, by rw [Finset.card_pair hab.ne]; omega⟩ := by
    ext; simp [letterOfCoord_val, Finset.card_pair hab.ne]
  have hlet' : letterOfCoord 2 (F.blockCoordIdx hB ⟨0, by rw [Finset.card_pair hab.ne]; omega⟩) =
      letterOfCoord 2 j₀ := by
    rw [hlet, hloc, h0, hj₀]
  have hv := congrArg Fin.val hlet'
  simp only [letterOfCoord_val] at hv
  exact Fin.ext (by omega)

omit [TopologicalSpace X] in
private theorem restrictTuple_pair {n : ℕ} (v : Fin (n + 1) → X) {a b : Fin (n + 1)} (hab : a < b) :
    ∀ m : Fin ((({a, b} : Finset (Fin (n + 1))).card - 1) + 1),
      restrictTuple v (Finset.insert_nonempty a {b}) m =
        ![v a, v b] (Fin.cast (by rw [Finset.card_pair hab.ne]) m) := by
  intro m
  rw [restrictTuple_apply]
  have hp := orderIsoOfFin_pair hab
  have hc : ({a, b} : Finset (Fin (n + 1))).card = 2 := Finset.card_pair hab.ne
  have hm : m.val = 0 ∨ m.val = 1 := by omega
  rcases hm with h0 | h1
  · have hm0 : m = ⟨0, by rw [hc]; omega⟩ := Fin.ext h0
    rw [hm0, hp.1]; rfl
  · have hm1 : m = ⟨1, by rw [hc]; omega⟩ := Fin.ext h1
    rw [hm1, hp.2]; rfl

private theorem fin_eq_zero_of_card_two {B : Finset (Fin 3)} (hB : B.card = 2)
    (r : Fin (B.card - 1)) : r = ⟨0, by omega⟩ :=
  Fin.ext (by omega)

/-- Extract the level-2 permutahedral hexagon coherence `Perm2 X μ A B C` from an all-orders
`InfinitelyCoherentComm X μ`. -/
def InfinitelyCoherentComm.toPerm2 (H : InfinitelyCoherentComm X μ) (A B C : X) :
    Perm2 X μ A B (H.toPerm1 A B) C (H.toPerm1 A C) (H.toPerm1 B C) where
  toFun i :=
    { toContinuousMap :=
        ⟨fun j ↦ H.simplex 2 ![A, B, C] (cube2OfPair i j),
          (H.simplex 2 ![A, B, C]).continuous.comp
            (continuous_cube2OfPair.comp (continuous_const.prodMk continuous_id))⟩
      source_eq := by
        let F : PermFacet 2 := ⟨[{0}, {1, 2}], by decide⟩
        have hp : cube2OfPair i (MooreInterval.zero 2) ∈ F.closedRegion := by
          rw [mem_closedRegion_iff]; intro k; fin_cases k
          · have hl : F.leftCount 0 = 0 := leftCount_of_compute rfl 0 0 (by decide)
            have hw : F.activeWidth 0 = 1 := activeWidth_of_compute rfl 0 1 (by decide)
            have hi1 : (i : ℝ) ≤ 1 := by simpa using i.le_natCast
            simp [cube2OfPair, hl, hw, i.nonneg, hi1]
          · have hl : F.leftCount 1 = 0 := leftCount_of_compute rfl 1 0 (by decide)
            have hw : F.activeWidth 1 = 0 := activeWidth_of_compute rfl 1 0 (by decide)
            simp [cube2OfPair, hl, hw]
        change H.simplex 2 ![A, B, C] (cube2OfPair i (MooreInterval.zero 2)) =
          μ A (H.toPerm1 B C i)
        rw [H.facet_eq F ![A, B, C] _ hp, InfinitelyCoherentComm.toPerm1_apply]
        rw [facetEval_def]; dsimp only [F]
        simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
        rw [mulList_pair μ]
        congr 1
        · exact simplex0_cast_eq H (by decide) A _ _ (restrictTuple_singleton ![A, B, C] 0)
        · refine simplex1_cast_eq H (by decide) B C _ _ i
            (restrictTuple_pair ![A, B, C] (a := 1) (b := 2) (by decide)) fun r ↦ ?_
          have hr0 := fin_eq_zero_of_card_two (B := {1, 2}) (by decide) r
          subst hr0; rw [coe_blockLocalPoint]
          have hbi : F.blockCoordIdx (B := {1, 2}) (by simp [F]) ⟨0, by decide⟩ = 0 :=
            blockCoordIdx_pair_eq (by decide) (by simp [F]) 0 (by rw [letterOfCoord_def]; decide)
          have hlc : F.leftCount 0 = 0 := leftCount_of_compute rfl 0 0 (by decide)
          rw [hbi, hlc]; simp [cube2OfPair]
      target_eq := by
        let F : PermFacet 2 := ⟨[{1, 2}, {0}], by decide⟩
        have hp : cube2OfPair i (MooreInterval.last 2) ∈ F.closedRegion := by
          rw [mem_closedRegion_iff]; intro k; fin_cases k
          · have hl : F.leftCount 0 = 0 := leftCount_of_compute rfl 0 0 (by decide)
            have hw : F.activeWidth 0 = 1 := activeWidth_of_compute rfl 0 1 (by decide)
            have hi1 : (i : ℝ) ≤ 1 := by simpa using i.le_natCast
            simp [cube2OfPair, hl, hw, i.nonneg, hi1]
          · have hl : F.leftCount 1 = 2 := leftCount_of_compute rfl 1 2 (by decide)
            have hw : F.activeWidth 1 = 0 := activeWidth_of_compute rfl 1 0 (by decide)
            simp [cube2OfPair, hl, hw]
        change H.simplex 2 ![A, B, C] (cube2OfPair i (MooreInterval.last 2)) =
          μ (H.toPerm1 B C i) A
        rw [H.facet_eq F ![A, B, C] _ hp, InfinitelyCoherentComm.toPerm1_apply]
        rw [facetEval_def]; dsimp only [F]
        simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
        rw [mulList_pair μ]
        congr 1
        · refine simplex1_cast_eq H (by decide) B C _ _ i
            (restrictTuple_pair ![A, B, C] (a := 1) (b := 2) (by decide)) fun r ↦ ?_
          have hr0 := fin_eq_zero_of_card_two (B := {1, 2}) (by decide) r
          subst hr0; rw [coe_blockLocalPoint]
          have hbi : F.blockCoordIdx (B := {1, 2}) (by simp [F]) ⟨0, by decide⟩ = 0 :=
            blockCoordIdx_pair_eq (by decide) (by simp [F]) 0 (by rw [letterOfCoord_def]; decide)
          have hlc : F.leftCount 0 = 0 := leftCount_of_compute rfl 0 0 (by decide)
          rw [hbi, hlc]; simp [cube2OfPair]
        · exact simplex0_cast_eq H (by decide) A _ _ (restrictTuple_singleton ![A, B, C] 0) }
  continuous_ambient := ContinuousMap.continuous_of_continuous_uncurry _
    ((H.simplex 2 ![A, B, C]).continuous.comp continuous_cube2OfPair)
  source_eq := by
    ext j
    rw [perm2LHS_apply]
    change H.simplex 2 ![A, B, C] (cube2OfPair (MooreInterval.zero 1) j) =
      mulDeriv μ A B C (H.toPerm1 A B) (H.toPerm1 A C) j
    rw [mulDeriv_def]
    split_ifs with hj
    · have hj1 : (j : ℝ) ≤ 1 := by simpa using hj
      let F : PermFacet 2 := ⟨[{0, 1}, {2}], by decide⟩
      have hp : cube2OfPair (MooreInterval.zero 1) j ∈ F.closedRegion := by
        rw [mem_closedRegion_iff]; intro k; fin_cases k
        · have hl : F.leftCount 0 = 0 := leftCount_of_compute rfl 0 0 (by decide)
          have hw : F.activeWidth 0 = 0 := activeWidth_of_compute rfl 0 0 (by decide)
          simp [cube2OfPair, hl, hw]
        · have hl : F.leftCount 1 = 0 := leftCount_of_compute rfl 1 0 (by decide)
          have hw : F.activeWidth 1 = 1 := activeWidth_of_compute rfl 1 1 (by decide)
          simp [cube2OfPair, hl, hw, j.nonneg, hj1]
      rw [H.facet_eq F ![A, B, C] _ hp, InfinitelyCoherentComm.toPerm1_apply]
      rw [facetEval_def]; dsimp only [F]
      simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
      rw [mulList_pair μ]
      congr 1
      · refine simplex1_cast_eq H (by decide) A B _ _ _
          (restrictTuple_pair ![A, B, C] (a := 0) (b := 1) (by decide)) fun r ↦ ?_
        have hr0 := fin_eq_zero_of_card_two (B := {0, 1}) (by decide) r
        subst hr0; rw [coe_blockLocalPoint]
        have hbi : F.blockCoordIdx (B := {0, 1}) (by simp [F]) ⟨0, by decide⟩ = 1 :=
          blockCoordIdx_pair_eq (by decide) (by simp [F]) 1 (by rw [letterOfCoord_def]; decide)
        have hlc : F.leftCount 1 = 0 := leftCount_of_compute rfl 1 0 (by decide)
        rw [hbi, hlc, MooreInterval.coe_leftProj, min_eq_left hj]; simp [cube2OfPair]
      · exact simplex0_cast_eq H (by decide) C _ _ (restrictTuple_singleton ![A, B, C] 2)
    · have hj' : (1 : ℝ) ≤ (j : ℝ) := by
        have hlt : (1 : ℝ) < (j : ℝ) := by simpa using not_le.1 hj
        linarith
      let F : PermFacet 2 := ⟨[{1}, {0, 2}], by decide⟩
      have hp : cube2OfPair (MooreInterval.zero 1) j ∈ F.closedRegion := by
        rw [mem_closedRegion_iff]; intro k; fin_cases k
        · have hl : F.leftCount 0 = 0 := leftCount_of_compute rfl 0 0 (by decide)
          have hw : F.activeWidth 0 = 0 := activeWidth_of_compute rfl 0 0 (by decide)
          simp [cube2OfPair, hl, hw]
        · have hl : F.leftCount 1 = 1 := leftCount_of_compute rfl 1 1 (by decide)
          have hw : F.activeWidth 1 = 1 := activeWidth_of_compute rfl 1 1 (by decide)
          have hj2 : (j : ℝ) ≤ 2 := by simpa using j.le_natCast
          simp [cube2OfPair, hl, hw]; constructor <;> linarith
      rw [H.facet_eq F ![A, B, C] _ hp, InfinitelyCoherentComm.toPerm1_apply]
      rw [facetEval_def]; dsimp only [F]
      simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
      rw [mulList_pair μ]
      congr 1
      · exact simplex0_cast_eq H (by decide) B _ _ (restrictTuple_singleton ![A, B, C] 1)
      · refine simplex1_cast_eq H (by decide) A C _ _ _
          (restrictTuple_pair ![A, B, C] (a := 0) (b := 2) (by decide)) fun r ↦ ?_
        have hr0 := fin_eq_zero_of_card_two (B := {0, 2}) (by decide) r
        subst hr0; rw [coe_blockLocalPoint]
        have hbi : F.blockCoordIdx (B := {0, 2}) (by simp [F]) ⟨0, by decide⟩ = 1 :=
          blockCoordIdx_pair_eq (by decide) (by simp [F]) 1 (by rw [letterOfCoord_def]; decide)
        have hlc : F.leftCount 1 = 1 := leftCount_of_compute rfl 1 1 (by decide)
        rw [hbi, hlc, MooreInterval.coe_rightProj]
        simp [cube2OfPair, max_eq_left (sub_nonneg.2 hj')]
  target_eq := by
    ext j
    rw [perm2RHS_apply]
    change H.simplex 2 ![A, B, C] (cube2OfPair (MooreInterval.last 1) j) =
      mulDeriv μ A C B (H.toPerm1 A C) (H.toPerm1 A B) j
    rw [mulDeriv_def]
    split_ifs with hj
    · have hj1 : (j : ℝ) ≤ 1 := by simpa using hj
      let F : PermFacet 2 := ⟨[{0, 2}, {1}], by decide⟩
      have hp : cube2OfPair (MooreInterval.last 1) j ∈ F.closedRegion := by
        rw [mem_closedRegion_iff]; intro k; fin_cases k
        · have hl : F.leftCount 0 = 1 := leftCount_of_compute rfl 0 1 (by decide)
          have hw : F.activeWidth 0 = 0 := activeWidth_of_compute rfl 0 0 (by decide)
          simp [cube2OfPair, hl, hw]
        · have hl : F.leftCount 1 = 0 := leftCount_of_compute rfl 1 0 (by decide)
          have hw : F.activeWidth 1 = 1 := activeWidth_of_compute rfl 1 1 (by decide)
          simp [cube2OfPair, hl, hw, j.nonneg, hj1]
      rw [H.facet_eq F ![A, B, C] _ hp, InfinitelyCoherentComm.toPerm1_apply]
      rw [facetEval_def]; dsimp only [F]
      simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
      rw [mulList_pair μ]
      congr 1
      · refine simplex1_cast_eq H (by decide) A C _ _ _
          (restrictTuple_pair ![A, B, C] (a := 0) (b := 2) (by decide)) fun r ↦ ?_
        have hr0 := fin_eq_zero_of_card_two (B := {0, 2}) (by decide) r
        subst hr0; rw [coe_blockLocalPoint]
        have hbi : F.blockCoordIdx (B := {0, 2}) (by simp [F]) ⟨0, by decide⟩ = 1 :=
          blockCoordIdx_pair_eq (by decide) (by simp [F]) 1 (by rw [letterOfCoord_def]; decide)
        have hlc : F.leftCount 1 = 0 := leftCount_of_compute rfl 1 0 (by decide)
        rw [hbi, hlc, MooreInterval.coe_leftProj, min_eq_left hj]; simp [cube2OfPair]
      · exact simplex0_cast_eq H (by decide) B _ _ (restrictTuple_singleton ![A, B, C] 1)
    · have hj' : (1 : ℝ) ≤ (j : ℝ) := by
        have hlt : (1 : ℝ) < (j : ℝ) := by simpa using not_le.1 hj
        linarith
      let F : PermFacet 2 := ⟨[{2}, {0, 1}], by decide⟩
      have hp : cube2OfPair (MooreInterval.last 1) j ∈ F.closedRegion := by
        rw [mem_closedRegion_iff]; intro k; fin_cases k
        · have hl : F.leftCount 0 = 1 := leftCount_of_compute rfl 0 1 (by decide)
          have hw : F.activeWidth 0 = 0 := activeWidth_of_compute rfl 0 0 (by decide)
          simp [cube2OfPair, hl, hw]
        · have hl : F.leftCount 1 = 1 := leftCount_of_compute rfl 1 1 (by decide)
          have hw : F.activeWidth 1 = 1 := activeWidth_of_compute rfl 1 1 (by decide)
          have hj2 : (j : ℝ) ≤ 2 := by simpa using j.le_natCast
          simp [cube2OfPair, hl, hw]; constructor <;> linarith
      rw [H.facet_eq F ![A, B, C] _ hp, InfinitelyCoherentComm.toPerm1_apply]
      rw [facetEval_def]; dsimp only [F]
      simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
      rw [mulList_pair μ]
      congr 1
      · exact simplex0_cast_eq H (by decide) C _ _ (restrictTuple_singleton ![A, B, C] 2)
      · refine simplex1_cast_eq H (by decide) A B _ _ _
          (restrictTuple_pair ![A, B, C] (a := 0) (b := 1) (by decide)) fun r ↦ ?_
        have hr0 := fin_eq_zero_of_card_two (B := {0, 1}) (by decide) r
        subst hr0; rw [coe_blockLocalPoint]
        have hbi : F.blockCoordIdx (B := {0, 1}) (by simp [F]) ⟨0, by decide⟩ = 1 :=
          blockCoordIdx_pair_eq (by decide) (by simp [F]) 1 (by rw [letterOfCoord_def]; decide)
        have hlc : F.leftCount 1 = 1 := leftCount_of_compute rfl 1 1 (by decide)
        rw [hbi, hlc, MooreInterval.coe_rightProj]
        simp [cube2OfPair, max_eq_left (sub_nonneg.2 hj')]

end LowDimExtraction

/-! ### Section 4: All-Orders Commutative and Non-Commutative Witnesses -/

section AllOrdersWitnesses

private theorem finset_univ_sort_eq_finRange (m : ℕ) :
    (Finset.univ : Finset (Fin m)).sort (· ≤ ·) = List.finRange m := by
  have hperm : ((Finset.univ : Finset (Fin m)).sort (· ≤ ·)).Perm (List.finRange m) :=
    (List.perm_ext_iff_of_nodup (Finset.univ.sort_nodup _) (List.nodup_finRange m)).2
      fun _ ↦ by simp
  exact hperm.eq_of_pairwise' (Finset.univ.pairwise_sort _)
    ((List.pairwise_lt_finRange m).imp le_of_lt)

/-- **All-orders commutative witness**: every commutative topological semigroup
`(X, · * ·)` is infinitely coherently homotopy commutative (`InfinitelyCoherentComm X (· * ·)`). -/
def commInfinitelyCoherentComm (X : Type u) [TopologicalSpace X] [CommSemigroup X]
    [ContinuousMul X] : InfinitelyCoherentComm X (· * ·) where
  simplex n v := ContinuousMap.const _ (mulFinset v Finset.univ Finset.univ_nonempty)
  zero_eq v _ := by
    change mulFinset v Finset.univ Finset.univ_nonempty = v 0
    rw [mulFinset_def]
    have hsort : ((Finset.univ : Finset (Fin 1)).sort (· ≤ ·)).map v = [v 0] := by
      rw [finset_univ_sort_eq_finRange 1]; rfl
    exact (mulList_congr (· * ·) hsort _).trans (mulList_singleton (· * ·) (v 0))
  facet_eq {n} F v p hp := by
    change mulFinset v Finset.univ Finset.univ_nonempty = facetEval (· * ·) _ F v p hp
    rw [← mulList_mulFinset_blocks F v]
    rw [facetEval_def]
    refine mulList_congr (· * ·) ?_ _
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_map_attach, getElem_map_attach]
    dsimp only [ContinuousMap.const_apply]
    set B := F.1[i]'(by simpa using hi₁)
    have hB : B.Nonempty := F.nonempty_of_mem (List.getElem_mem _)
    rw [mulFinset_def, mulFinset_def]
    refine mulList_congr (· * ·) ?_ _
    rw [sort_orderIsoOfFin_eq B hB, finset_univ_sort_eq_finRange ((B.card - 1) + 1), List.map_map]
    exact List.map_congr_left fun m _ ↦ (restrictTuple_apply v hB m).symm

/-- Closed-form continuous permutahedron map on `MooreCube n` for the non-commutative strictly
associative topological semigroup `(ℝ, leftProjMul)`:
`leftProjEval v p = (1 - t) * v 0 + t * leftProjEval (v ∘ succ) (p ∘ castSucc)`
with `t = min (p (last n)) 1`. -/
def leftProjEval : ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → MooreCube n → ℝ
  | 0, v, _ => v 0
  | n + 1, v, p =>
    let t := min (p (Fin.last n) : ℝ) 1
    (1 - t) * v 0 + t * leftProjEval (fun i ↦ v i.succ) (fun j ↦ p j.castSucc)

/-- Continuity of `leftProjEval v : MooreCube n → ℝ` for every `n : ℕ`. -/
theorem continuous_leftProjEval : ∀ {n : ℕ} (v : Fin (n + 1) → ℝ),
    Continuous (leftProjEval v)
  | 0, _ => continuous_const
  | n + 1, v => by
    have ht : Continuous fun p : MooreCube (n + 1) ↦ min (p (Fin.last n) : ℝ) 1 :=
      (MooreInterval.continuous_coe.comp (continuous_apply (Fin.last n))).min continuous_const
    have hrec : Continuous fun p : MooreCube (n + 1) ↦
        leftProjEval (fun i ↦ v i.succ) (fun j ↦ p j.castSucc) :=
      (continuous_leftProjEval (fun i ↦ v i.succ)).comp
        (continuous_pi fun j ↦ continuous_apply j.castSucc)
    exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul hrec)

private theorem head_restrictPred_eq {n : ℕ} (F : PermFacet (n + 1))
    (hne : (pullBlock Fin.succ (F.1[0]'F.length_pos)).Nonempty) :
    F.restrictPred.1[0]'F.restrictPred.length_pos = pullBlock Fin.succ (F.1[0]'F.length_pos) := by
  rcases List.exists_cons_of_ne_nil (facet_ne_nil F) with ⟨B, Bs, hF⟩
  have hB : F.1[0]'F.length_pos = B := by simp [hF]
  rw [hB] at hne ⊢
  have hval : F.restrictPred.1 =
      pullBlock Fin.succ B :: ((Bs.map (pullBlock Fin.succ)).filter fun C ↦ decide C.Nonempty) := by
    rw [restrictPred_val, hF, List.map_cons, List.filter_cons]
    simp [hne]
  simp [hval]

private theorem leftProjEval_facet_eq :
    ∀ {n : ℕ} (F : PermFacet n) (v : Fin (n + 1) → ℝ) (p : MooreCube n) (hp : p ∈ F.closedRegion),
      leftProjEval v p =
        leftProjEval (restrictTuple v (F.nonempty_of_mem (List.getElem_mem F.length_pos)))
          (F.blockLocalPoint (List.getElem_mem F.length_pos) p hp)
  | 0, F, v, p, _ => by
    have hF0 : F = PermFacet.uniqueZero := F.eq_uniqueZero
    subst hF0
    have hcard0 : (PermFacet.uniqueZero.1[0]'PermFacet.uniqueZero.length_pos).card - 1 = 0 := by
      simp
    have hcast0 : ∀ (k : ℕ) (hk : k = 0) (w : Fin (k + 1) → ℝ) (q : MooreCube k),
        w ⟨0, by omega⟩ = v 0 → v 0 = leftProjEval w q := by
      intro k hk w q hw; subst hk; exact hw.symm
    refine hcast0 _ hcard0 _ _ ?_
    rw [restrictTuple_apply]
    congr 1; exact Fin.ext (by omega)
  | n + 1, F, v, p, hp => by
    set B₀ := F.1[0]'F.length_pos
    have hB₀mem : B₀ ∈ F.1 := List.getElem_mem F.length_pos
    have hB₀ne : B₀.Nonempty := F.nonempty_of_mem hB₀mem
    set F' : PermFacet n := F.restrictPred
    set p' : MooreCube n := fun j ↦ p j.castSucc
    have hp' : p' ∈ F'.closedRegion := by
      rw [mem_closedRegion_iff]; intro j
      have h := (mem_closedRegion_iff.1 hp) j.castSucc
      rwa [F.leftCount_castSucc j, F.activeWidth_castSucc j] at h
    have ih := leftProjEval_facet_eq F' (fun i ↦ v i.succ) p' hp'
    set B₀' := F'.1[0]'F'.length_pos
    have hB₀'mem : B₀' ∈ F'.1 := List.getElem_mem F'.length_pos
    have hB₀'ne : B₀'.Nonempty := F'.nonempty_of_mem hB₀'mem
    by_cases h0 : (0 : Fin (n + 2)) ∈ B₀
    · have hidx0 : F.blockIdx 0 = ⟨0, F.length_pos⟩ := F.blockIdx_eq_of_mem h0
      have hlc_last : F.leftCount (Fin.last n) = 0 := by
        rw [leftCount_eq_card_filter, letterOfCoord_last, hidx0]; simp
      by_cases hcard1 : B₀.card = 1
      · have hB₀_eq : B₀ = {0} := Finset.eq_singleton_iff_unique_mem.2
          ⟨h0, fun x hx ↦ Finset.card_le_one.1 hcard1.le x hx 0 h0⟩
        have haw_last : F.activeWidth (Fin.last n) = 0 := by
          rw [activeWidth_eq_card_filter, letterOfCoord_last, hidx0,
            Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ ⟨hx0, hxidx⟩
          have hxB : x ∈ B₀ := (F.mem_getElem_iff_eq_blockIdx (i := ⟨0, F.length_pos⟩)).2 hxidx
          rw [hB₀_eq, Finset.mem_singleton] at hxB
          exact ne_of_gt hx0 hxB
        have hp_last : (p (Fin.last n) : ℝ) = 0 := by
          have h := (mem_closedRegion_iff.1 hp) (Fin.last n)
          rw [hlc_last, haw_last] at h; norm_num at h; linarith
        simp only [leftProjEval, hp_last, min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
        have hzero_dim : B₀.card - 1 = 0 := by omega
        have hcast0 : ∀ (k : ℕ) (hk : k = 0) (w : Fin (k + 1) → ℝ) (q : MooreCube k),
            w ⟨0, by omega⟩ = v 0 → leftProjEval w q = v 0 := by
          intro k hk w q hw; subst hk; exact hw
        have h1 : (1 - (0 : ℝ)) * v 0 + 0 * leftProjEval (fun i ↦ v i.succ) p' = v 0 := by ring
        rw [h1]; symm
        refine hcast0 _ hzero_dim _ _ ?_
        rw [restrictTuple_apply]
        have hmem : (B₀.orderIsoOfFin (by have := hB₀ne.card_pos; omega) ⟨0, by omega⟩).1 ∈ B₀ :=
          (B₀.orderIsoOfFin (by have := hB₀ne.card_pos; omega) ⟨0, by omega⟩).2
        have hx0 : (B₀.orderIsoOfFin (by have := hB₀ne.card_pos; omega) ⟨0, by omega⟩).1 = 0 :=
          Finset.mem_singleton.1 (hB₀_eq ▸ hmem)
        exact congrArg v hx0
      · have hcard_ge2 : 2 ≤ B₀.card := by have := hB₀ne.card_pos; omega
        have hne_pre : (pullBlock Fin.succ B₀).Nonempty := by
          rcases Finset.exists_mem_ne hcard_ge2 (0 : Fin (n + 2)) with ⟨x, hx, hne0⟩
          exact ⟨x.pred hne0, (mem_pullBlock _ _ _).2 (by simpa using hx)⟩
        have hB₀'_eq : B₀' = pullBlock Fin.succ B₀ := head_restrictPred_eq F hne_pre
        have hcard_rel : B₀.card = B₀'.card + 1 := by
          have hbij : B₀'.card = (B₀.erase 0).card := by
            rw [hB₀'_eq]
            refine Finset.card_bij (fun y _ ↦ y.succ) ?_ ?_ ?_
            · intro y hy
              exact Finset.mem_erase.2 ⟨Fin.succ_ne_zero y, (mem_pullBlock _ _ _).1 hy⟩
            · intro y₁ _ y₂ _ h; exact Fin.succ_injective _ h
            · intro x hx
              rcases Finset.mem_erase.1 hx with ⟨hne0, hxB⟩
              exact ⟨x.pred hne0, (mem_pullBlock _ _ _).2 (by simpa using hxB),
                Fin.succ_pred x hne0⟩
          rw [hbij, Finset.card_erase_of_mem h0]; omega
        have hdim_rel : B₀.card - 1 = (B₀'.card - 1) + 1 := by
          have := hB₀'ne.card_pos; omega
        have hcard0_eq : B₀.card = (B₀.card - 1) + 1 := by have := hB₀ne.card_pos; omega
        have hcard1_eq : B₀'.card = (B₀'.card - 1) + 1 := by have := hB₀'ne.card_pos; omega
        have he0 : (B₀.orderIsoOfFin hcard0_eq ⟨0, by omega⟩).1 = 0 := by
          set e := B₀.orderIsoOfFin hcard0_eq
          by_contra hne
          have hgt : (0 : Fin (n + 2)) < (e ⟨0, by omega⟩).1 := Fin.pos_of_ne_zero hne
          have h0' : (e (e.symm ⟨0, h0⟩)).1 < (e ⟨0, by omega⟩).1 := by simpa using hgt
          exact Fin.not_lt_zero _ (e.strictMono.lt_iff_lt.1 h0')
        have he_succ : ∀ m : Fin ((B₀'.card - 1) + 1),
            (B₀.orderIsoOfFin hcard0_eq ⟨m.val + 1, by omega⟩).1 =
              (B₀'.orderIsoOfFin hcard1_eq m).1.succ := by
          set e0 := B₀.orderIsoOfFin hcard0_eq
          set e1 := B₀'.orderIsoOfFin hcard1_eq
          let g : Fin (((B₀'.card - 1) + 1) + 1) → B₀ :=
            Fin.cases (⟨0, h0⟩ : B₀) fun m ↦
              ⟨(e1 m).1.succ, (mem_pullBlock _ _ _).1 (hB₀'_eq ▸ (e1 m).2)⟩
          have hstrict : StrictMono g := by
            intro a b hab
            refine Fin.cases (motive := fun a ↦ a < b → g a < g b) ?_ ?_ a hab
            · intro hb
              refine Fin.cases (motive := fun b ↦ 0 < b → g 0 < g b)
                (fun h ↦ (lt_irrefl _ h).elim) (fun _ _ ↦ Fin.succ_pos _) b hb
            · intro m₁ hb
              refine Fin.cases (motive := fun b ↦ m₁.succ < b → g m₁.succ < g b)
                (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun m₂ h ↦ ?_) b hb
              exact Fin.succ_lt_succ_iff.2 (e1.strictMono (Fin.succ_lt_succ_iff.1 h))
          have hsurj : Function.Surjective g := by
            rintro ⟨x, hx⟩
            by_cases hx0 : x = 0
            · subst hx0; exact ⟨0, rfl⟩
            · have hx' : x.pred hx0 ∈ B₀' := by
                rw [hB₀'_eq]; exact (mem_pullBlock _ _ _).2 (by simpa using hx)
              exact ⟨(e1.symm ⟨x.pred hx0, hx'⟩).succ, by simp [g]⟩
          let iso : Fin (((B₀'.card - 1) + 1) + 1) ≃o B₀ :=
            hstrict.orderIsoOfSurjective g hsurj
          intro m
          have huniq : iso.trans e0.symm = Fin.castOrderIso (by omega) := Subsingleton.elim _ _
          have h1 := congrArg (fun f ↦ (e0 (f m.succ)).1) huniq
          have h2 : (e1 m).1.succ = (e0 (Fin.cast (by omega) m.succ)).1 := by
            simpa [iso, g, OrderIso.trans_apply] using h1
          exact (congrArg (fun r ↦ (e0 r).1) (Fin.ext (by simp))).trans h2.symm
        have hlast_coord :
            F.blockCoordIdx hB₀mem ⟨B₀'.card - 1, by omega⟩ = Fin.last n := by
          have hlet := F.letterOfCoord_blockCoordIdx hB₀mem ⟨B₀'.card - 1, by omega⟩
          have hidx_zero : letterOfCoord (B₀.card - 1) ⟨B₀'.card - 1, by omega⟩ =
              ⟨0, by omega⟩ := by ext; simp [letterOfCoord_val]; omega
          have hlet' : letterOfCoord (n + 1) (F.blockCoordIdx hB₀mem ⟨B₀'.card - 1, by omega⟩) =
              0 := by
            rw [hlet, hidx_zero]; exact he0
          have hv := congrArg Fin.val hlet'
          simp only [letterOfCoord_val, Fin.val_zero] at hv
          exact Fin.ext (by simp; omega)
        have hcast_coord : ∀ k : Fin (B₀'.card - 1),
            F.blockCoordIdx hB₀mem ⟨k.val, by omega⟩ = (F'.blockCoordIdx hB₀'mem k).castSucc := by
          intro k
          have h1 := F.letterOfCoord_blockCoordIdx hB₀mem ⟨k.val, by omega⟩
          have h2 := F'.letterOfCoord_blockCoordIdx hB₀'mem k
          have hidx_eq : letterOfCoord (B₀.card - 1) ⟨k.val, by omega⟩ =
              ⟨(letterOfCoord (B₀'.card - 1) k).val + 1, by omega⟩ := by
            ext; simp [letterOfCoord_val]; omega
          have h1' : letterOfCoord (n + 1) (F.blockCoordIdx hB₀mem ⟨k.val, by omega⟩) =
              (letterOfCoord n (F'.blockCoordIdx hB₀'mem k)).succ := by
            rw [h1, hidx_eq, he_succ (letterOfCoord (B₀'.card - 1) k), ← h2]
          have hv := congrArg Fin.val h1'
          simp only [letterOfCoord_val, Fin.val_succ] at hv
          exact Fin.ext (by simp; omega)
        rw [leftProjEval, ih]
        symm
        have hrew : ∀ (d : ℕ) (hd : d = (B₀'.card - 1) + 1)
            (w : Fin (d + 1) → ℝ) (q : MooreCube d),
            w ⟨0, by omega⟩ = v 0 →
            (∀ r : Fin ((B₀'.card - 1) + 1),
              w ⟨r.val + 1, by omega⟩ = restrictTuple (fun i ↦ v i.succ) hB₀'ne r) →
            (q ⟨B₀'.card - 1, by omega⟩ : ℝ) = (p (Fin.last n) : ℝ) →
            (∀ k : Fin (B₀'.card - 1),
              (q ⟨k.val, by omega⟩ : ℝ) = (F'.blockLocalPoint hB₀'mem p' hp' k : ℝ)) →
            leftProjEval w q =
              (1 - min (p (Fin.last n) : ℝ) 1) * v 0 +
                min (p (Fin.last n) : ℝ) 1 *
                  leftProjEval (restrictTuple (fun i ↦ v i.succ) hB₀'ne)
                    (F'.blockLocalPoint hB₀'mem p' hp') := by
          intro d hd w q hw0 hws hql hqk
          subst hd
          change (1 - min (q (Fin.last (B₀'.card - 1)) : ℝ) 1) * w 0 +
              min (q (Fin.last (B₀'.card - 1)) : ℝ) 1 *
                leftProjEval (fun r ↦ w r.succ) (fun k ↦ q k.castSucc) = _
          have hw0' : w 0 = v 0 := hw0
          have hql' : (q (Fin.last (B₀'.card - 1)) : ℝ) = (p (Fin.last n) : ℝ) := hql
          rw [hw0', hql',
            show (fun r ↦ w r.succ) = restrictTuple (fun i ↦ v i.succ) hB₀'ne from
              funext fun r ↦ hws r,
            show (fun k ↦ q k.castSucc) = F'.blockLocalPoint hB₀'mem p' hp' from
              funext fun k ↦ MooreInterval.ext (hqk k)]
        refine hrew _ hdim_rel _ _ ?_ (fun r ↦ ?_) ?_ (fun k ↦ ?_)
        · rw [restrictTuple_apply]; exact congrArg v he0
        · rw [restrictTuple_apply, restrictTuple_apply]; exact congrArg v (he_succ r)
        · rw [coe_blockLocalPoint, hlast_coord, hlc_last]; simp
        · rw [coe_blockLocalPoint, coe_blockLocalPoint, hcast_coord k, F.leftCount_castSucc]
    · have hidx0_pos : 0 < (F.blockIdx 0).val := by
        by_contra hle
        have h0eq : F.blockIdx 0 = ⟨0, F.length_pos⟩ := Fin.ext (by dsimp; omega)
        exact h0 ((F.mem_getElem_iff_eq_blockIdx (i := ⟨0, F.length_pos⟩)).2 h0eq)
      have hlc_ge1 : 1 ≤ F.leftCount (Fin.last n) := by
        rw [leftCount_eq_card_filter, letterOfCoord_last]
        rcases hB₀ne with ⟨x, hx⟩
        refine Finset.one_le_card.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · exact Fin.pos_of_ne_zero (fun h ↦ h0 (h ▸ hx))
        · rw [F.blockIdx_eq_of_mem (i := ⟨0, F.length_pos⟩) hx]; exact hidx0_pos
      have hp_ge1 : (1 : ℝ) ≤ (p (Fin.last n) : ℝ) := by
        have h1 : (F.leftCount (Fin.last n) : ℝ) ≤ (p (Fin.last n) : ℝ) :=
          ((mem_closedRegion_iff.1 hp) (Fin.last n)).1
        have h2 : (1 : ℝ) ≤ (F.leftCount (Fin.last n) : ℝ) := by exact_mod_cast hlc_ge1
        linarith
      have hne_pre : (pullBlock Fin.succ B₀).Nonempty := by
        rcases hB₀ne with ⟨x, hx⟩
        have hne0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
        exact ⟨x.pred hne0, (mem_pullBlock _ _ _).2 (by simpa using hx)⟩
      have hB₀'_eq : B₀' = pullBlock Fin.succ B₀ := head_restrictPred_eq F hne_pre
      have hcard_eq : B₀'.card = B₀.card := by
        rw [hB₀'_eq]
        refine Finset.card_bij (fun y _ ↦ y.succ) ?_ ?_ ?_
        · intro y hy; exact (mem_pullBlock _ _ _).1 hy
        · intro y₁ _ y₂ _ h; exact Fin.succ_injective _ h
        · intro x hx
          have hne0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
          exact ⟨x.pred hne0, (mem_pullBlock _ _ _).2 (by simpa using hx), Fin.succ_pred x hne0⟩
      have hcard0_eq : B₀.card = (B₀.card - 1) + 1 := by have := hB₀ne.card_pos; omega
      have hcard1_eq : B₀'.card = (B₀'.card - 1) + 1 := by have := hB₀'ne.card_pos; omega
      have he_eq : ∀ m : Fin ((B₀'.card - 1) + 1),
          (B₀.orderIsoOfFin hcard0_eq (Fin.cast (by rw [hcard_eq]) m)).1 =
            (B₀'.orderIsoOfFin hcard1_eq m).1.succ := by
        set e0 := B₀.orderIsoOfFin hcard0_eq
        set e1 := B₀'.orderIsoOfFin hcard1_eq
        let g : Fin ((B₀'.card - 1) + 1) → B₀ := fun m ↦
          ⟨(e1 m).1.succ, (mem_pullBlock _ _ _).1 (hB₀'_eq ▸ (e1 m).2)⟩
        have hstrict : StrictMono g := fun a b h ↦ Fin.succ_lt_succ_iff.2 (e1.strictMono h)
        have hsurj : Function.Surjective g := by
          rintro ⟨x, hx⟩
          have hne0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
          have hx' : x.pred hne0 ∈ B₀' := by
            rw [hB₀'_eq]; exact (mem_pullBlock _ _ _).2 (by simpa using hx)
          exact ⟨e1.symm ⟨x.pred hne0, hx'⟩, by simp [g]⟩
        let iso : Fin ((B₀'.card - 1) + 1) ≃o B₀ := hstrict.orderIsoOfSurjective g hsurj
        intro m
        have huniq : iso.trans e0.symm = Fin.castOrderIso (by rw [hcard_eq]) :=
          Subsingleton.elim _ _
        have h1 := congrArg (fun f ↦ (e0 (f m)).1) huniq
        simpa [iso, g, OrderIso.trans_apply] using h1.symm
      have hcoord_eq : ∀ k : Fin (B₀'.card - 1),
          F.blockCoordIdx hB₀mem (Fin.cast (by rw [hcard_eq]) k) =
            (F'.blockCoordIdx hB₀'mem k).castSucc := by
        intro k
        have h1 := F.letterOfCoord_blockCoordIdx hB₀mem (Fin.cast (by rw [hcard_eq]) k)
        have h2 := F'.letterOfCoord_blockCoordIdx hB₀'mem k
        have hidx : letterOfCoord (B₀.card - 1) (Fin.cast (by rw [hcard_eq]) k) =
            Fin.cast (by rw [hcard_eq]) (letterOfCoord (B₀'.card - 1) k) := by
          ext; simp [letterOfCoord_val, hcard_eq]
        have h1' : letterOfCoord (n + 1) (F.blockCoordIdx hB₀mem (Fin.cast (by rw [hcard_eq]) k)) =
            (letterOfCoord n (F'.blockCoordIdx hB₀'mem k)).succ := by
          rw [h1, hidx, he_eq (letterOfCoord (B₀'.card - 1) k), ← h2]
        have hv := congrArg Fin.val h1'
        simp only [letterOfCoord_val, Fin.val_succ] at hv
        exact Fin.ext (by simp; omega)
      simp only [leftProjEval, min_eq_right hp_ge1, sub_self, zero_mul, zero_add, one_mul]
      rw [ih]
      have hcast_eq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
          (w₁ : Fin (k₁ + 1) → ℝ) (w₂ : Fin (k₂ + 1) → ℝ)
          (q₁ : MooreCube k₁) (q₂ : MooreCube k₂),
          (∀ m : Fin (k₁ + 1), w₁ m = w₂ (Fin.cast (by omega) m)) →
          (∀ j : Fin k₁, (q₁ j : ℝ) = (q₂ (Fin.cast hk j) : ℝ)) →
          leftProjEval w₁ q₁ = leftProjEval w₂ q₂ := by
        intro k₁ k₂ hk w₁ w₂ q₁ q₂ hw hq'; subst hk
        rw [show w₁ = w₂ from funext hw, show q₁ = q₂ from funext fun j ↦ MooreInterval.ext (hq' j)]
      refine hcast_eq (B₀'.card - 1) (B₀.card - 1) (by rw [hcard_eq]) _ _ _ _
        (fun m ↦ ?_) (fun j ↦ ?_)
      · rw [restrictTuple_apply, restrictTuple_apply]; exact (congrArg v (he_eq m)).symm
      · rw [coe_blockLocalPoint, coe_blockLocalPoint, hcoord_eq j, F.leftCount_castSucc]

/-- **All-orders non-commutative witness**: the strictly associative non-commutative topological
semigroup `(ℝ, leftProjMul)` admits an explicit, non-constant all-orders permutahedral coherence
system `InfinitelyCoherentComm ℝ leftProjMul`. -/
def leftProjInfinitelyCoherentComm : InfinitelyCoherentComm ℝ leftProjMul where
  simplex n v := ⟨leftProjEval v, continuous_leftProjEval v⟩
  zero_eq _ _ := rfl
  facet_eq {n} F v p hp := by
    dsimp only [ContinuousMap.coe_mk]; rw [facetEval_def]
    rcases List.exists_cons_of_ne_nil (facet_ne_nil F) with ⟨B₀, Bs, hF⟩
    have h0 := leftProjEval_facet_eq F v p hp
    refine h0.trans ?_
    have hlist : (F.1.attach.map fun ⟨B, hB⟩ ↦
        leftProjEval (restrictTuple v (F.nonempty_of_mem hB)) (F.blockLocalPoint hB p hp)) =
        leftProjEval (restrictTuple v (F.nonempty_of_mem (List.getElem_mem F.length_pos)))
          (F.blockLocalPoint (List.getElem_mem F.length_pos) p hp) ::
          (Bs.attach.map fun ⟨B, hB⟩ ↦
            leftProjEval
              (restrictTuple v (F.nonempty_of_mem (hF.symm ▸ List.mem_cons_of_mem B₀ hB)))
              (F.blockLocalPoint (hF.symm ▸ List.mem_cons_of_mem B₀ hB) p hp)) := by
      refine List.ext_getElem (by simp [hF]) fun i hi₁ hi₂ ↦ ?_
      have hcast : ∀ (D₁ D₂ : Finset (Fin (n + 1))) (hD : D₁ = D₂)
          (h₁ : D₁ ∈ F.1) (h₂ : D₂ ∈ F.1),
          leftProjEval (restrictTuple v (F.nonempty_of_mem h₁)) (F.blockLocalPoint h₁ p hp) =
            leftProjEval (restrictTuple v (F.nonempty_of_mem h₂)) (F.blockLocalPoint h₂ p hp) := by
        intro D₁ D₂ hD _ _; subst hD; rfl
      cases i with
      | zero =>
        rw [getElem_map_attach, List.getElem_cons_zero]
      | succ j =>
        rw [getElem_map_attach, List.getElem_cons_succ, getElem_map_attach]
        have hj : F.1[j + 1]'(by simpa using hi₁) = Bs[j]'(by simpa using hi₂) := by simp [hF]
        exact hcast _ _ hj _ _
    exact (mulList_leftProj _ _).symm.trans (mulList_congr leftProjMul hlist.symm _)

/-- The non-commutative all-orders witness `leftProjInfinitelyCoherentComm` is genuinely
non-constant already at level 1 (`toPerm1 0 1` connects `0` to `1`). -/
theorem leftProjInfinitelyCoherentComm_nonconst :
    leftProjInfinitelyCoherentComm.toPerm1 0 1 (MooreInterval.zero 1) ≠
      leftProjInfinitelyCoherentComm.toPerm1 0 1 (MooreInterval.last 1) := by
  rw [InfinitelyCoherentComm.toPerm1_apply, InfinitelyCoherentComm.toPerm1_apply]
  change leftProjEval ![0, 1] (cube1OfInterval (MooreInterval.zero 1)) ≠
    leftProjEval ![0, 1] (cube1OfInterval (MooreInterval.last 1))
  simp [leftProjEval, cube1OfInterval]

end AllOrdersWitnesses

end

end Papers.arxiv_2407_10891
