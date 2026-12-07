module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Grašič, Chris Mouron, Andrej
   Taranenko, "The strong vertex span of trees", arXiv:2412.03266 (v2),
   https://arxiv.org/abs/2412.03266v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam
public import Papers.arxiv_2412_03266.RootedCenter
public import Papers.arxiv_2412_03266.TreeSpan

/-!
# Linear-Time Algorithms for Rooted Subtree Height and Strong Vertex Span of Trees

Formalization of Algorithms 1 and 2 and Theorems 3.5 and 3.6 from Section 3 of Grašič, Mouron,
and Taranenko (`arXiv:2412.03266v2`), under standard Lean axioms.

## Main declarations

- **Top-three insertion & DFS height algorithm (Algorithm 1)**:
  `topThreeInsert`, `DfsHeightState`, `algHeightAux`, `algHeightNeighborStep`, `algHeight`,
  `algHeight_vertex_spec`, `algHeight_spec`, `algHeight_steps_le`.
- **Two-sweep center/radius finder & linear-time strong vertex span algorithm (Algorithm 2)**:
  `isPathAdjList`, `isPathAdjList_spec`, `findTreeCenterAndRadius`,
  `findTreeCenterAndRadius_spec`, `algStrongVertexSpan`, `algStrongVertexSpan_spec`.
- **Concrete executable witnesses**: `algStrongVertexSpan_pathGraph_four`,
  `subdividedStarSevenAdjList`, `algStrongVertexSpan_subdividedStarSeven`.

## Source correspondence

- Section 3, Algorithm 1 and Theorem 3.5:
  `topThreeInsert`, `DfsHeightState`, `algHeightAux`, `algHeightNeighborStep`, `algHeight`,
  `algHeight_vertex_spec`, `algHeight_spec`, `algHeight_steps_le`.
- Section 3, Algorithm 2 and Theorem 3.6:
  `isPathAdjList`, `isPathAdjList_spec`, `findTreeCenterAndRadius`,
  `findTreeCenterAndRadius_spec`, `algStrongVertexSpan`, `algStrongVertexSpan_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03266

open scoped SimpleGraph

/-! ### 1. Top-Three Reach Maintenance and DFS Subtree Height (Algorithm 1) -/

section AlgHeight

/-- Maintains the three largest reach values `(r₁, r₂, r₃)` in non-increasing order when inserting
a new candidate reach `x`. -/
def topThreeInsert (r₁ r₂ r₃ x : ℕ) : ℕ × ℕ × ℕ :=
  if r₁ < x then (x, r₁, r₂)
  else if r₂ < x then (r₁, x, r₂)
  else if r₃ < x then (r₁, r₂, x)
  else (r₁, r₂, r₃)

private lemma topThreeInsert_of_le_first {r₁ r₂ r₃ x : ℕ} (hx : x ≤ r₁) :
    topThreeInsert r₁ r₂ r₃ x =
      (r₁, if r₂ < x then x else r₂, if r₂ < x then r₂ else if r₃ < x then x else r₃) := by
  dsimp only [topThreeInsert]
  split_ifs <;> simp_all [Prod.mk.injEq] <;> omega

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private lemma insertDesc_nil (x : ℕ) : insertDesc x [] = [x] := rfl

private lemma insertDesc_cons (x y : ℕ) (ys : List ℕ) :
    insertDesc x (y :: ys) = if y ≤ x then x :: y :: ys else y :: insertDesc x ys := rfl

private lemma mem_insertDesc {x z : ℕ} {L : List ℕ} (hz : z ∈ insertDesc x L) : z ∈ x :: L := by
  induction L with
  | nil =>
    dsimp only [insertDesc] at hz
    exact hz
  | cons y ys ih =>
    dsimp only [insertDesc] at hz
    split_ifs at hz
    · exact hz
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp (ih hz') with rfl | hz''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'')

private lemma insertDesc_pairwise_ge {x : ℕ} {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) :
    (insertDesc x L).Pairwise (· ≥ ·) := by
  induction L with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    dsimp only [insertDesc]
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hL
    split_ifs with hyx
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hyx
      · exact hyx.trans' (hy z hz')
    · refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rcases List.mem_cons.mp (mem_insertDesc hz) with rfl | hz'
      · omega
      · exact hy z hz'

private lemma perm_insertDesc (x : ℕ) (L : List ℕ) : (insertDesc x L).Perm (x :: L) := by
  induction L with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    dsimp only [insertDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma topThreeInsert_eq_getD_insertDesc {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) (x : ℕ) :
    topThreeInsert (L.getD 0 0) (L.getD 1 0) (L.getD 2 0) x =
      ((insertDesc x L).getD 0 0, (insertDesc x L).getD 1 0, (insertDesc x L).getD 2 0) := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, L'⟩⟩⟩
  · dsimp only [topThreeInsert]
    simp only [insertDesc_nil, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> simp_all
  · dsimp only [topThreeInsert]
    simp only [insertDesc_cons, insertDesc_nil, List.getD_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    split_ifs <;> simp_all <;> omega
  · obtain ⟨hab, -⟩ := List.pairwise_cons.mp hL
    simp only [List.mem_singleton, forall_eq] at hab
    dsimp only [topThreeInsert]
    simp only [insertDesc_cons, insertDesc_nil, List.getD_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    split_ifs <;> simp_all <;> omega
  · obtain ⟨ha, hbcL⟩ := List.pairwise_cons.mp hL
    obtain ⟨hb, -⟩ := List.pairwise_cons.mp hbcL
    have hab : a ≥ b := ha b (List.mem_cons_self)
    have hbc : b ≥ c := hb c (List.mem_cons_self)
    dsimp only [topThreeInsert]
    simp only [insertDesc_cons, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> simp_all <;> omega

private lemma topTwoInsert_eq_getD_insertDesc {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) (x : ℕ) :
    (if L.getD 0 0 < x then x else L.getD 0 0,
      if L.getD 0 0 < x then L.getD 0 0 else if L.getD 1 0 < x then x else L.getD 1 0) =
      ((insertDesc x L).getD 0 0, (insertDesc x L).getD 1 0) := by
  rcases L with _ | ⟨a, _ | ⟨b, L'⟩⟩
  · simp only [insertDesc_nil, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> simp_all
  · simp only [insertDesc_cons, insertDesc_nil, List.getD_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    split_ifs <;> simp_all <;> omega
  · obtain ⟨ha, -⟩ := List.pairwise_cons.mp hL
    have hab : a ≥ b := ha b (List.mem_cons_self)
    simp only [insertDesc_cons, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> simp_all <;> omega

/-- Mutable state maintained across the recursive DFS subtree-height traversal: visited flags,
the three reach registers `R₁`, `R₂`, `R₃`, and the cumulative neighbor-inspection count `steps`. -/
@[ext]
structure DfsHeightState (n : ℕ) where
  /-- Whether each vertex has been visited by the DFS traversal. -/
  visited : Fin n → Bool
  /-- Top reach register `R₁(v)` (initialized to `rad(T)` for `v ≠ c` and `0` for `v = c`). -/
  r₁ : Fin n → ℕ
  /-- Second reach register `R₂(v)` (initialized to `0`). -/
  r₂ : Fin n → ℕ
  /-- Third reach register `R₃(v)` (initialized to `0`). -/
  r₃ : Fin n → ℕ
  /-- Number of adjacency-list edge inspections performed so far. -/
  steps : ℕ

mutual

/-- Fuel-bounded recursive DFS traversal computing the height of the subtree rooted at `v` in a
tree rooted at `c` while maintaining top-three component reaches. -/
def algHeightAux {n : ℕ} (A : SimpleGraph.AdjListGraph n) (c : Fin n) :
    ℕ → Fin n → DfsHeightState n → ℕ × DfsHeightState n
  | 0, v, st =>
    let st₁ : DfsHeightState n := { st with visited := Function.update st.visited v true }
    (if v ≠ c then st₁.r₂ v else st₁.r₁ v, st₁)
  | fuel + 1, v, st =>
    let st₀ : DfsHeightState n := { st with visited := Function.update st.visited v true }
    let st₁ : DfsHeightState n := (A.adj v).foldl (algHeightNeighborStep A c fuel v) st₀
    (if v ≠ c then st₁.r₂ v else st₁.r₁ v, st₁)

/-- One neighbor-loop iteration of the DFS subtree-height traversal at vertex `v` for neighbor
`u`. -/
def algHeightNeighborStep {n : ℕ} (A : SimpleGraph.AdjListGraph n) (c : Fin n)
    (fuel : ℕ) (v : Fin n) (acc : DfsHeightState n) (u : Fin n) : DfsHeightState n :=
  let acc' : DfsHeightState n := { acc with steps := acc.steps + 1 }
  if acc'.visited u then acc'
  else
    let res := algHeightAux A c fuel u acc'
    let tup := topThreeInsert (res.2.r₁ v) (res.2.r₂ v) (res.2.r₃ v) (res.1 + 1)
    { res.2 with
      r₁ := Function.update res.2.r₁ v tup.1
      r₂ := Function.update res.2.r₂ v tup.2.1
      r₃ := Function.update res.2.r₃ v tup.2.2 }

end

/-- Top-level DFS subtree-height call at vertex `v` in a tree rooted at `c`, using fuel `n`. -/
def algHeight {n : ℕ} (A : SimpleGraph.AdjListGraph n) (c v : Fin n)
    (st : DfsHeightState n) : ℕ × DfsHeightState n :=
  algHeightAux A c n v st

/-- Initial DFS register state for central root `c` and radius `rad`. -/
def initialDfsState (n : ℕ) (c : Fin n) (rad : ℕ) : DfsHeightState n where
  visited := fun _ ↦ false
  r₁ := fun v ↦ if v ≠ c then rad else 0
  r₂ := fun _ ↦ 0
  r₃ := fun _ ↦ 0
  steps := 0

private lemma algHeightAux_step_monotone {n : ℕ} (A : SimpleGraph.AdjListGraph n) (c : Fin n)
    (fuel : ℕ) (v : Fin n) (st : DfsHeightState n) :
    (∀ x, st.visited x = true → (algHeightAux A c fuel v st).2.visited x = true) ∧
      (algHeightAux A c fuel v st).2.visited v = true ∧
      st.steps ≤ (algHeightAux A c fuel v st).2.steps := by
  induction fuel generalizing v st with
  | zero =>
    simp only [algHeightAux.eq_1]
    refine ⟨fun x hx ↦ ?_, by simp, le_rfl⟩
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv, hx]
  | succ fuel ih =>
    simp only [algHeightAux.eq_2]
    set st₀ : DfsHeightState n := { st with visited := Function.update st.visited v true }
    have hst₀_mon : ∀ x, st.visited x = true → st₀.visited x = true := fun x hx ↦ by
      dsimp only [st₀]; by_cases hxv : x = v
      · subst hxv; simp
      · simp [hxv, hx]
    have hst₀_v : st₀.visited v = true := by dsimp only [st₀]; simp
    suffices hfold : ∀ (L : List (Fin n)) (acc : DfsHeightState n),
        (∀ x, acc.visited x = true →
          (L.foldl (algHeightNeighborStep A c fuel v) acc).visited x = true) ∧
        acc.steps ≤ (L.foldl (algHeightNeighborStep A c fuel v) acc).steps by
      obtain ⟨h1, h2⟩ := hfold (A.adj v) st₀
      exact ⟨fun x hx ↦ h1 x (hst₀_mon x hx), h1 v hst₀_v, h2⟩
    intro L acc
    induction L generalizing acc with
    | nil => exact ⟨fun _ hx ↦ hx, le_rfl⟩
    | cons u us ihL =>
      rw [List.foldl_cons, algHeightNeighborStep.eq_1]
      dsimp only
      split_ifs with hu
      · obtain ⟨h1, h2⟩ := ihL { acc with steps := acc.steps + 1 }
        exact ⟨fun x hx ↦ h1 x hx, (Nat.le_succ _).trans h2⟩
      · obtain ⟨hih1, _, hih2⟩ := ih u { acc with steps := acc.steps + 1 }
        obtain ⟨h1, h2⟩ := ihL _
        exact ⟨fun x hx ↦ h1 x (hih1 x hx), (Nat.le_succ _).trans (hih2.trans h2)⟩

private lemma algHeightAux_and_foldl_preserves_not_visited {n : ℕ}
    (A : SimpleGraph.AdjListGraph n) (c : Fin n) :
    ∀ (fuel : ℕ),
      (∀ (v : Fin n) (st : DfsHeightState n) {x : Fin n},
        (algHeightAux A c fuel v st).2.visited x = false →
        (algHeightAux A c fuel v st).2.r₁ x = st.r₁ x ∧
        (algHeightAux A c fuel v st).2.r₂ x = st.r₂ x ∧
        (algHeightAux A c fuel v st).2.r₃ x = st.r₃ x) ∧
      (∀ (v : Fin n) (L : List (Fin n)) (acc : DfsHeightState n) {x : Fin n},
        acc.visited v = true →
        (L.foldl (algHeightNeighborStep A c fuel v) acc).visited x = false →
        (L.foldl (algHeightNeighborStep A c fuel v) acc).r₁ x = acc.r₁ x ∧
        (L.foldl (algHeightNeighborStep A c fuel v) acc).r₂ x = acc.r₂ x ∧
        (L.foldl (algHeightNeighborStep A c fuel v) acc).r₃ x = acc.r₃ x) := by
  have hfold_step :
      ∀ (fuel : ℕ),
        (∀ (v : Fin n) (st : DfsHeightState n) {x : Fin n},
          (algHeightAux A c fuel v st).2.visited x = false →
          (algHeightAux A c fuel v st).2.r₁ x = st.r₁ x ∧
          (algHeightAux A c fuel v st).2.r₂ x = st.r₂ x ∧
          (algHeightAux A c fuel v st).2.r₃ x = st.r₃ x) →
        ∀ (v : Fin n) (L : List (Fin n)) (acc : DfsHeightState n) {x : Fin n},
          acc.visited v = true →
          (L.foldl (algHeightNeighborStep A c fuel v) acc).visited x = false →
          (L.foldl (algHeightNeighborStep A c fuel v) acc).r₁ x = acc.r₁ x ∧
          (L.foldl (algHeightNeighborStep A c fuel v) acc).r₂ x = acc.r₂ x ∧
          (L.foldl (algHeightNeighborStep A c fuel v) acc).r₃ x = acc.r₃ x := by
    intro fuel ih_aux v L acc x hacc_v hL_false
    have hxv : x ≠ v := by
      intro hxv
      subst hxv
      have htv : (L.foldl (algHeightNeighborStep A c fuel x) acc).visited x = true := by
        clear hL_false
        induction L generalizing acc with
        | nil => exact hacc_v
        | cons u us ihL =>
          rw [List.foldl_cons, algHeightNeighborStep.eq_1]
          dsimp only
          split_ifs with hu
          · exact ihL { acc with steps := acc.steps + 1 } hacc_v
          · exact ihL _ ((algHeightAux_step_monotone A c fuel u _).1 x hacc_v)
      rw [htv] at hL_false
      simp at hL_false
    induction L generalizing acc with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons u us ihL =>
      rw [List.foldl_cons, algHeightNeighborStep.eq_1] at hL_false ⊢
      dsimp only at hL_false ⊢
      split_ifs at hL_false ⊢ with hu
      · exact ihL { acc with steps := acc.steps + 1 } hacc_v hL_false
      · set cur0 :=
          let res := algHeightAux A c fuel u { acc with steps := acc.steps + 1 }
          let tup := topThreeInsert (res.2.r₁ v) (res.2.r₂ v) (res.2.r₃ v) (res.1 + 1)
          { res.2 with
            r₁ := Function.update res.2.r₁ v tup.1
            r₂ := Function.update res.2.r₂ v tup.2.1
            r₃ := Function.update res.2.r₃ v tup.2.2 }
        have hnext_v : cur0.visited v = true :=
          (algHeightAux_step_monotone A c fuel u _).1 v hacc_v
        obtain ⟨hr1_tail, hr2_tail, hr3_tail⟩ := ihL cur0 hnext_v hL_false
        have hnext_x :
            (algHeightAux A c fuel u { acc with steps := acc.steps + 1 }).2.visited x = false := by
          by_contra hxt
          have hxtrue :
              (algHeightAux A c fuel u { acc with steps := acc.steps + 1 }).2.visited x = true :=
            Bool.eq_true_of_not_eq_false hxt
          have hfin_true : (us.foldl (algHeightNeighborStep A c fuel v) cur0).visited x = true := by
            have hcur0 : cur0.visited x = true := hxtrue
            clear hr1_tail hr2_tail hr3_tail hL_false ihL hacc_v hnext_v hxv
            clear_value cur0
            induction us generalizing cur0 with
            | nil => exact hcur0
            | cons w ws ihw =>
              rw [List.foldl_cons, algHeightNeighborStep.eq_1]
              dsimp only
              split_ifs with hw
              · exact ihw { cur0 with steps := cur0.steps + 1 } hcur0
              · exact ihw _ ((algHeightAux_step_monotone A c fuel w _).1 x hcur0)
          rw [hfin_true] at hL_false
          simp at hL_false
        obtain ⟨hr1_u, hr2_u, hr3_u⟩ := ih_aux u { acc with steps := acc.steps + 1 } hnext_x
        dsimp only [cur0] at hr1_tail hr2_tail hr3_tail
        rw [Function.update_of_ne hxv] at hr1_tail hr2_tail hr3_tail
        exact ⟨hr1_tail.trans hr1_u, hr2_tail.trans hr2_u, hr3_tail.trans hr3_u⟩
  intro fuel
  induction fuel with
  | zero =>
    have haux0 : ∀ (v : Fin n) (st : DfsHeightState n) {x : Fin n},
        (algHeightAux A c 0 v st).2.visited x = false →
        (algHeightAux A c 0 v st).2.r₁ x = st.r₁ x ∧
        (algHeightAux A c 0 v st).2.r₂ x = st.r₂ x ∧
        (algHeightAux A c 0 v st).2.r₃ x = st.r₃ x := by
      intro v st x _
      rw [algHeightAux.eq_1]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨haux0, hfold_step 0 haux0⟩
  | succ fuel ih =>
    have hauxS : ∀ (v : Fin n) (st : DfsHeightState n) {x : Fin n},
        (algHeightAux A c (fuel + 1) v st).2.visited x = false →
        (algHeightAux A c (fuel + 1) v st).2.r₁ x = st.r₁ x ∧
        (algHeightAux A c (fuel + 1) v st).2.r₂ x = st.r₂ x ∧
        (algHeightAux A c (fuel + 1) v st).2.r₃ x = st.r₃ x := by
      intro v st x hx
      rw [algHeightAux.eq_2] at hx ⊢
      dsimp only at hx ⊢
      set st₀ : DfsHeightState n := { st with visited := Function.update st.visited v true }
      exact ih.2 v (A.adj v) st₀ (by simp [st₀]) hx
    exact ⟨hauxS, hfold_step (fuel + 1) hauxS⟩

private lemma foldl_algHeightNeighborStep_preserves_not_visited {n : ℕ}
    (A : SimpleGraph.AdjListGraph n) (c : Fin n) (fuel : ℕ) (v : Fin n)
    (L : List (Fin n)) (acc : DfsHeightState n) {x : Fin n}
    (hacc_v : acc.visited v = true)
    (hL_false : (L.foldl (algHeightNeighborStep A c fuel v) acc).visited x = false) :
    (L.foldl (algHeightNeighborStep A c fuel v) acc).r₁ x = acc.r₁ x ∧
    (L.foldl (algHeightNeighborStep A c fuel v) acc).r₂ x = acc.r₂ x ∧
    (L.foldl (algHeightNeighborStep A c fuel v) acc).r₃ x = acc.r₃ x :=
  (algHeightAux_and_foldl_preserves_not_visited A c fuel).2 v L acc hacc_v hL_false

private def unvisitedCount {n : ℕ} (vis : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦ vis x = false).card

private lemma unvisitedCount_update_true {n : ℕ} {vis : Fin n → Bool} {v : Fin n}
    (hv : vis v = false) :
    unvisitedCount (Function.update vis v true) + 1 = unvisitedCount vis := by
  have hsub : (Finset.univ.filter fun x : Fin n ↦ Function.update vis v true x = false) =
      (Finset.univ.filter fun x : Fin n ↦ vis x = false).erase v := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv]
  have hmem : v ∈ Finset.univ.filter (fun x : Fin n ↦ vis x = false) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  rw [unvisitedCount, hsub, Finset.card_erase_add_one hmem, unvisitedCount]

private lemma unvisitedCount_anti {n : ℕ} {vis₁ vis₂ : Fin n → Bool}
    (hmon : ∀ x, vis₁ x = true → vis₂ x = true) :
    unvisitedCount vis₂ ≤ unvisitedCount vis₁ := by
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  by_contra h1
  have ht : vis₁ x = true := Bool.eq_true_of_not_eq_false h1
  have := hmon x ht
  rw [hx] at this
  exact Bool.false_ne_true this

private lemma algHeightAux_spec_induction {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {T : SimpleGraph (Fin n)} (hA : A.Represents T) (hT : T.IsTree) {c : Fin n}
    (hc : c ∈ T.center) :
    ∀ (fuel : ℕ) (v : Fin n) (st : DfsHeightState n),
      unvisitedCount st.visited ≤ fuel →
      (∀ x : Fin n, hT.IsAncestor c v x → st.visited x = false) →
      (∀ u : Fin n, u ∈ A.adj v → ¬ hT.IsAncestor c v u → st.visited u = true) →
      (∀ x : Fin n, hT.IsAncestor c v x → st.r₁ x = if x ≠ c then T.radius.toNat else 0) →
      (∀ x : Fin n, hT.IsAncestor c v x → st.r₂ x = 0) →
      (∀ x : Fin n, hT.IsAncestor c v x → st.r₃ x = 0) →
      let res := algHeightAux A c fuel v st
      res.1 = subtreeHeight hT c v ∧
      (∀ x : Fin n, hT.IsAncestor c v x → res.2.visited x = true) ∧
      (∀ x : Fin n, ¬ hT.IsAncestor c v x → res.2.visited x = st.visited x) ∧
      (∀ x : Fin n, ¬ hT.IsAncestor c v x →
        res.2.r₁ x = st.r₁ x ∧ res.2.r₂ x = st.r₂ x ∧ res.2.r₃ x = st.r₃ x) ∧
      (∀ x : Fin n, hT.IsAncestor c v x →
        res.2.r₁ x = (if x ≠ c then T.radius.toNat else nthCompReach T x 1) ∧
        res.2.r₂ x = nthCompReach T x 2 ∧
        res.2.r₃ x = nthCompReach T x 3) ∧
      res.2.steps ≤ st.steps + ∑ x ∈ (Set.toFinite (hT.sector c v)).toFinset, (A.adj x).length := by
  intro fuel
  classical
  induction fuel with
  | zero =>
    intro v st hfuel hst_unvis
    have hv_false : st.visited v = false := hst_unvis v (hT.isAncestor_refl c v)
    have hpos : 0 < unvisitedCount st.visited :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_false⟩⟩
    omega
  | succ fuel ih =>
    intro v st hfuel hst_unvis hst_par_vis hr₁_init hr₂_init hr₃_init
    have hv_false : st.visited v = false := hst_unvis v (hT.isAncestor_refl c v)
    simp only [algHeightAux.eq_2]
    set st₀ : DfsHeightState n := { st with visited := Function.update st.visited v true }
    have hst₀_cnt : unvisitedCount st₀.visited ≤ fuel := by
      dsimp only [st₀]
      have := unvisitedCount_update_true hv_false
      omega
    have hanc_eq : ∀ u : Fin n, u ∈ A.adj v →
        (hT.IsAncestor c v u ↔ hT.IsChild c v u) := fun u hu ↦ by
      have hadj : T.Adj v u := (hA.mem_adj_iff v u).mp hu
      refine ⟨fun hanc ↦ (hT.isChild_def c v u).mpr ⟨hadj, hanc⟩, fun hch ↦ hch.isAncestor⟩
    have hpart : ∀ {u : Fin n}, hT.IsChild c v u →
        ∀ {x : Fin n}, hT.IsAncestor c u x → hT.IsAncestor c v x := fun hu _ hx ↦
      hT.isAncestor_trans hu.isAncestor hx
    have hdisj : ∀ {u₁ u₂ : Fin n}, hT.IsChild c v u₁ → hT.IsChild c v u₂ → u₁ ≠ u₂ →
        ∀ {x : Fin n}, hT.IsAncestor c u₁ x → ¬ hT.IsAncestor c u₂ x := fun hu₁ hu₂ hne _ hx₁ hx₂ ↦
      Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hu₁ hu₂ hne) hx₁ hx₂
    have hnot_v : ∀ {u : Fin n}, hT.IsChild c v u → ¬ hT.IsAncestor c u v := fun hu hanc ↦
      hu.ne (hT.isAncestor_antisymm hu.isAncestor hanc)
    let stepFn : DfsHeightState n × List ℕ → Fin n → DfsHeightState n × List ℕ :=
      fun p u ↦
        let a' : DfsHeightState n := { p.1 with steps := p.1.steps + 1 }
        if a'.visited u then (a', p.2)
        else
          let res := algHeightAux A c fuel u a'
          let tup := topThreeInsert (res.2.r₁ v) (res.2.r₂ v) (res.2.r₃ v) (res.1 + 1)
          ({ res.2 with
              r₁ := Function.update res.2.r₁ v tup.1
              r₂ := Function.update res.2.r₂ v tup.2.1
              r₃ := Function.update res.2.r₃ v tup.2.2 },
            insertDesc (res.1 + 1) p.2)
    have hfold_inv : ∀ (pre suf : List (Fin n)),
        A.adj v = pre ++ suf →
        let initPair : DfsHeightState n × List ℕ := (st₀, [])
        let cur := pre.foldl stepFn initPair
        (∀ x : Fin n,
          (x = v ∨ ∃ u ∈ pre, hT.IsChild c v u ∧ hT.IsAncestor c u x) →
          cur.1.visited x = true) ∧
        (∀ x : Fin n, x ≠ v →
          (∀ u ∈ pre, hT.IsChild c v u → ¬ hT.IsAncestor c u x) →
          cur.1.visited x = st.visited x) ∧
        (∀ x : Fin n, ¬ hT.IsAncestor c v x →
          cur.1.r₁ x = st.r₁ x ∧ cur.1.r₂ x = st.r₂ x ∧ cur.1.r₃ x = st.r₃ x) ∧
        (∀ u ∈ pre, ∀ (hu : hT.IsChild c v u) (x : Fin n), hT.IsAncestor c u x →
          cur.1.r₁ x = (if x ≠ c then T.radius.toNat else nthCompReach T x 1) ∧
          cur.1.r₂ x = nthCompReach T x 2 ∧
          cur.1.r₃ x = nthCompReach T x 3) ∧
        (cur.2.Pairwise (· ≥ ·) ∧
          (cur.2 : Multiset ℕ) =
            (pre.filter (fun u ↦ decide (hT.IsChild c v u)) : Multiset (Fin n)).map
              (fun u ↦ subtreeHeight hT c u + 1)) ∧
        (if v ≠ c then
          cur.1.r₁ v = T.radius.toNat ∧
          cur.1.r₂ v = cur.2.getD 0 0 ∧
          cur.1.r₃ v = cur.2.getD 1 0
        else
          cur.1.r₁ v = cur.2.getD 0 0 ∧
          cur.1.r₂ v = cur.2.getD 1 0 ∧
          cur.1.r₃ v = cur.2.getD 2 0) ∧
        cur.1.steps ≤ st.steps + pre.length +
          ∑ u ∈ pre.toFinset.filter (fun u ↦ hT.IsChild c v u),
            ∑ x ∈ (Set.toFinite (hT.sector c u)).toFinset, (A.adj x).length := by
      intro pre
      induction pre using List.reverseRecOn with
      | nil =>
        intro suf _
        dsimp only [List.foldl_nil]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro x (rfl | ⟨_, hu, _⟩)
          · simp [st₀]
          · simp at hu
        · intro x hxv _
          simp [st₀, hxv]
        · intro x _
          exact ⟨rfl, rfl, rfl⟩
        · intro u hu; simp at hu
        · exact ⟨List.Pairwise.nil, rfl⟩
        · dsimp only [st₀]
          have hvanc : hT.IsAncestor c v v := hT.isAncestor_refl c v
          split_ifs with hvc
          · refine ⟨?_, hr₂_init v hvanc, hr₃_init v hvanc⟩
            rw [hr₁_init v hvanc, ite_eq_left_of_eq_true _ _ (eq_true hvc)]
          · refine ⟨?_, hr₂_init v hvanc, hr₃_init v hvanc⟩
            rw [hr₁_init v hvanc, ite_eq_right_of_eq_false _ _ (eq_false hvc)]
            simp
        · simp [st₀]
      | append_singleton pre u ihpre =>
        intro suf hsplit
        have hsplit' : A.adj v = pre ++ (u :: suf) := by simpa using hsplit
        obtain ⟨ih_vis_in, ih_vis_out, ih_out, ih_sub, ih_list, ih_reg, ih_steps⟩ :=
          ihpre (u :: suf) hsplit'
        dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := pre.foldl stepFn (st₀, [])
        have hu_adj_mem : u ∈ A.adj v := by rw [hsplit]; simp
        have hnodup_v : (A.adj v).Nodup := hA.nodup v
        rw [hsplit] at hnodup_v
        have hu_not_pre : u ∉ pre := by
          intro hmem
          have hdisj_l := List.nodup_append.mp (List.nodup_append.mp hnodup_v).1
          exact hdisj_l.2.2 u hmem u (List.mem_cons_self) rfl
        have hu_vis_iff : cur.1.visited u = true ↔ ¬ hT.IsChild c v u := by
          have huv : u ≠ v := ((hA.mem_adj_iff v u).mp hu_adj_mem).ne'
          have hu_not_in_pre : ∀ w ∈ pre, hT.IsChild c v w → ¬ hT.IsAncestor c w u := by
            intro w hw_pre hw_ch hw_anc
            by_cases huch : hT.IsChild c v u
            · have hw_ne : w ≠ u := fun h ↦ hu_not_pre (h ▸ hw_pre)
              exact hdisj hw_ch huch hw_ne hw_anc (hT.isAncestor_refl c u)
            · have hnot_anc : ¬ hT.IsAncestor c v u := mt (hanc_eq u hu_adj_mem).mp huch
              exact hnot_anc (hpart hw_ch hw_anc)
          rw [ih_vis_out u huv hu_not_in_pre]
          constructor
          · intro hst_u huch
            rw [hst_unvis u huch.isAncestor] at hst_u
            exact Bool.false_ne_true hst_u
          · intro hnot_ch
            exact hst_par_vis u hu_adj_mem (mt (hanc_eq u hu_adj_mem).mp hnot_ch)
        by_cases huch : hT.IsChild c v u
        · have hu_unvis : cur.1.visited u = false :=
            Bool.eq_false_iff.mpr (mt hu_vis_iff.mp (not_not.mpr huch))
          have hsub_unvis : ∀ x : Fin n, hT.IsAncestor c u x → cur.1.visited x = false := by
            intro x hx_anc
            have hxv : x ≠ v := fun h ↦ hnot_v huch (h ▸ hx_anc)
            have hx_not_in_pre : ∀ w ∈ pre, hT.IsChild c v w → ¬ hT.IsAncestor c w x := by
              intro w hw_pre hw_ch hw_anc
              have hw_ne : w ≠ u := fun h ↦ hu_not_pre (h ▸ hw_pre)
              exact hdisj hw_ch huch hw_ne hw_anc hx_anc
            rw [ih_vis_out x hxv hx_not_in_pre]
            exact hst_unvis x (hpart huch hx_anc)
          have hsub_par_vis : ∀ z : Fin n, z ∈ A.adj u → ¬ hT.IsAncestor c u z →
              cur.1.visited z = true := by
            intro z hz_adj hz_not_anc
            have hadj_uz : T.Adj u z := (hA.mem_adj_iff u z).mp hz_adj
            rcases hT.adj_iff_isChild_or_isChild.mp hadj_uz with hch_uz | hch_zu
            · exact (hz_not_anc hch_uz.isAncestor).elim
            · have hzv : z = v := by
                have hp1 : hT.treeParent c u = z := (hT.treeParent_eq_iff huch.ne_root).mpr hch_zu
                have hp2 : hT.treeParent c u = v := (hT.treeParent_eq_iff huch.ne_root).mpr huch
                exact hp1.symm.trans hp2
              exact ih_vis_in z (Or.inl hzv)
          have hpre_pres : ∀ x : Fin n, cur.1.visited x = false →
              cur.1.r₁ x = st.r₁ x ∧ cur.1.r₂ x = st.r₂ x ∧ cur.1.r₃ x = st.r₃ x := by
            have hfold_eq : ∀ (L : List (Fin n)) (p : DfsHeightState n × List ℕ),
                L.foldl (algHeightNeighborStep A c fuel v) p.1 = (L.foldl stepFn p).1 := by
              intro L
              induction L with
              | nil => intro p; rfl
              | cons z zs ihL =>
                intro p
                simp only [List.foldl_cons]
                have hstep1 : algHeightNeighborStep A c fuel v p.1 z = (stepFn p z).1 := by
                  rw [algHeightNeighborStep]
                  dsimp only [stepFn]
                  split_ifs <;> rfl
                rw [hstep1]
                exact ihL (stepFn p z)
            intro x hx_false
            have hcur1 : cur.1 = pre.foldl (algHeightNeighborStep A c fuel v) st₀ :=
              (hfold_eq pre (st₀, [])).symm
            rw [hcur1] at hx_false ⊢
            exact foldl_algHeightNeighborStep_preserves_not_visited A c fuel v pre st₀
              (by simp [st₀]) hx_false
          have hsub_r₁ : ∀ x : Fin n, hT.IsAncestor c u x →
              cur.1.r₁ x = if x ≠ c then T.radius.toNat else 0 := fun x hx ↦
            (hpre_pres x (hsub_unvis x hx)).1.trans (hr₁_init x (hpart huch hx))
          have hsub_r₂ : ∀ x : Fin n, hT.IsAncestor c u x → cur.1.r₂ x = 0 := fun x hx ↦
            (hpre_pres x (hsub_unvis x hx)).2.1.trans (hr₂_init x (hpart huch hx))
          have hsub_r₃ : ∀ x : Fin n, hT.IsAncestor c u x → cur.1.r₃ x = 0 := fun x hx ↦
            (hpre_pres x (hsub_unvis x hx)).2.2.trans (hr₃_init x (hpart huch hx))
          have hcur_cnt : unvisitedCount cur.1.visited ≤ fuel := by
            have hmon : ∀ x, st₀.visited x = true → cur.1.visited x = true := by
              intro x hx
              dsimp only [st₀] at hx
              by_cases hxv : x = v
              · exact ih_vis_in x (Or.inl hxv)
              · simp only [Function.update_of_ne hxv] at hx
                by_cases h_in : ∃ w ∈ pre, hT.IsChild c v w ∧ hT.IsAncestor c w x
                · exact ih_vis_in x (Or.inr h_in)
                · push Not at h_in
                  exact (ih_vis_out x hxv h_in).trans hx
            exact (unvisitedCount_anti hmon).trans hst₀_cnt
          set cur' : DfsHeightState n := { cur.1 with steps := cur.1.steps + 1 }
          obtain ⟨hrec_h, hrec_vis_in, hrec_vis_out, hrec_out, hrec_sub, hrec_steps⟩ :=
            ih u cur' hcur_cnt hsub_unvis hsub_par_vis hsub_r₁ hsub_r₂ hsub_r₃
          dsimp only [stepFn]
          simp only [hu_unvis, Bool.false_eq_true, ↓reduceIte]
          set res := algHeightAux A c fuel u cur'
          have hv_not_u : ¬ hT.IsAncestor c u v := hnot_v huch
          obtain ⟨hr1_v, hr2_v, hr3_v⟩ := hrec_out v hv_not_u
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro x (hxv | ⟨w, hw, hw_ch, hw_anc⟩)
            · subst x
              exact (hrec_vis_out v hv_not_u).trans (ih_vis_in v (Or.inl rfl))
            · rw [List.mem_append, List.mem_singleton] at hw
              rcases hw with hw_pre | rfl
              · have hwu_ne : w ≠ u := fun h ↦ hu_not_pre (h ▸ hw_pre)
                have hxu_not : ¬ hT.IsAncestor c u x := hdisj hw_ch huch hwu_ne hw_anc
                exact (hrec_vis_out x hxu_not).trans
                  (ih_vis_in x (Or.inr ⟨w, hw_pre, hw_ch, hw_anc⟩))
              · exact hrec_vis_in x hw_anc
          · intro x hxv hx_not
            have hx_not_u : ¬ hT.IsAncestor c u x :=
              hx_not u (List.mem_append_right _ (List.mem_singleton.mpr rfl)) huch
            have hx_not_pre : ∀ w ∈ pre, hT.IsChild c v w → ¬ hT.IsAncestor c w x :=
              fun w hw hw_ch ↦ hx_not w (List.mem_append_left _ hw) hw_ch
            exact (hrec_vis_out x hx_not_u).trans (ih_vis_out x hxv hx_not_pre)
          · intro x hx
            have hx_ne_v : x ≠ v := fun h ↦ hx (h ▸ hT.isAncestor_refl c v)
            have hx_not_u : ¬ hT.IsAncestor c u x := fun hxu ↦ hx (hpart huch hxu)
            simp only [Function.update_of_ne hx_ne_v]
            obtain ⟨h1, h2, h3⟩ := hrec_out x hx_not_u
            obtain ⟨h1', h2', h3'⟩ := ih_out x hx
            exact ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩
          · intro w hw hw_ch x hx
            rw [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw_pre | rfl
            · have hwu_ne : w ≠ u := fun h ↦ hu_not_pre (h ▸ hw_pre)
              have hx_ne_v : x ≠ v := fun h ↦ hnot_v hw_ch (h ▸ hx)
              have hx_not_u : ¬ hT.IsAncestor c u x := hdisj hw_ch huch hwu_ne hx
              simp only [Function.update_of_ne hx_ne_v]
              obtain ⟨h1, h2, h3⟩ := hrec_out x hx_not_u
              obtain ⟨h1', h2', h3'⟩ := ih_sub w hw_pre hw_ch x hx
              exact ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩
            · have hx_ne_v : x ≠ v := fun h ↦ hnot_v hw_ch (h ▸ hx)
              simp only [Function.update_of_ne hx_ne_v]
              exact hrec_sub x hx
          · have hmset_filter : ((insertDesc (res.1 + 1) cur.2 : List ℕ) : Multiset ℕ) =
                ((pre ++ [u]).filter (fun w ↦ decide (hT.IsChild c v w)) : Multiset (Fin n)).map
                  (fun w ↦ subtreeHeight hT c w + 1) := by
              have hfilt_u : [u].filter (fun w ↦ decide (hT.IsChild c v w)) = [u] := by
                simp only [List.filter_cons, huch, decide_true, ↓reduceIte, List.filter_nil]
              rw [Multiset.coe_eq_coe.mpr (perm_insertDesc _ _), ← Multiset.cons_coe, ih_list.2,
                List.filter_append, hfilt_u, ← Multiset.coe_add, Multiset.map_add,
                Multiset.coe_singleton, Multiset.map_singleton, hrec_h, add_comm,
                ← Multiset.singleton_add, add_comm]
            refine ⟨insertDesc_pairwise_ge ih_list.1, hmset_filter⟩
          · have hmset_filter : ((insertDesc (res.1 + 1) cur.2 : List ℕ) : Multiset ℕ) =
                ((pre ++ [u]).filter (fun w ↦ decide (hT.IsChild c v w)) : Multiset (Fin n)).map
                  (fun w ↦ subtreeHeight hT c w + 1) := by
              have hfilt_u : [u].filter (fun w ↦ decide (hT.IsChild c v w)) = [u] := by
                simp only [List.filter_cons, huch, decide_true, ↓reduceIte, List.filter_nil]
              rw [Multiset.coe_eq_coe.mpr (perm_insertDesc _ _), ← Multiset.cons_coe, ih_list.2,
                List.filter_append, hfilt_u, ← Multiset.coe_add, Multiset.map_add,
                Multiset.coe_singleton, Multiset.map_singleton, hrec_h, add_comm,
                ← Multiset.singleton_add, add_comm]
            have hsub_perm_sorted :
                ∃ sufL : List ℕ, (sortedChildReaches hT c v).Perm
                  ((insertDesc (res.1 + 1) cur.2) ++ sufL) := by
              classical
              let S := (Set.toFinite (hT.children c v)).toFinset
              let subF : Finset (Fin n) := (pre ++ [u]).toFinset.filter (fun w ↦ hT.IsChild c v w)
              have hsubF : subF ⊆ S := fun w hw ↦ by
                have hw' := (Finset.mem_filter.mp hw).2
                exact (Set.Finite.mem_toFinset _).mpr ((hT.mem_children_iff).mpr hw')
              have hnodup_f : ((pre ++ [u]).filter (fun w ↦ decide (hT.IsChild c v w))).Nodup :=
                (List.nodup_append.mp hnodup_v).1.filter _
              have hmset_sub : ((insertDesc (res.1 + 1) cur.2 : List ℕ) : Multiset ℕ) =
                  subF.val.map (fun w ↦ subtreeHeight hT c w + 1) := by
                have hfin_eq : subF.val =
                    ((pre ++ [u]).filter (fun w ↦ decide (hT.IsChild c v w)) :
                      Multiset (Fin n)) := by
                  rw [← List.dedup_eq_self.mpr hnodup_f]
                  change subF.val =
                    ((pre ++ [u]).filter (fun w ↦ decide (hT.IsChild c v w))).toFinset.val
                  refine congrArg Finset.val (Finset.ext fun w ↦ ?_)
                  simp [subF]; tauto
                exact hmset_filter.trans (congrArg _ hfin_eq.symm)
              let T' := S \ subF
              have hdisjT : Disjoint subF T' := Finset.disjoint_sdiff
              have hunion : subF ∪ T' = S := Finset.union_sdiff_of_subset hsubF
              have hunion_val : S.val = subF.val + T'.val := by
                rw [← hunion, ← Finset.disjUnion_eq_union subF T' hdisjT, Finset.disjUnion_val]
              refine ⟨(T'.val.map (fun w ↦ subtreeHeight hT c w + 1)).toList, ?_⟩
              rw [← Multiset.coe_eq_coe, coe_sortedChildReaches]
              change Multiset.map (fun w ↦ subtreeHeight hT c w + 1) S.val = _
              rw [hunion_val, Multiset.map_add, ← Multiset.coe_add, hmset_sub, Multiset.coe_toList]
            obtain ⟨sufL, hperm_all⟩ := hsub_perm_sorted
            have hmem_head : (insertDesc (res.1 + 1) cur.2).getD 0 0 ∈
                insertDesc (res.1 + 1) cur.2 := by
              have hlen : 0 < (insertDesc (res.1 + 1) cur.2).length := by
                have := (perm_insertDesc (res.1 + 1) cur.2).length_eq
                simp at this; omega
              rcases hL : insertDesc (res.1 + 1) cur.2 with _ | ⟨x₀, xs⟩
              · simp [hL] at hlen
              · exact List.mem_cons_self
            have hhead_in_sorted : (insertDesc (res.1 + 1) cur.2).getD 0 0 ∈
                sortedChildReaches hT c v :=
              hperm_all.mem_iff.mpr (List.mem_append_left _ hmem_head)
            simp only [Function.update_self]
            split_ifs with hvc
            · obtain ⟨hr1_eq, hr2_eq, hr3_eq⟩ :
                  cur.1.r₁ v = T.radius.toNat ∧
                  cur.1.r₂ v = cur.2.getD 0 0 ∧
                  cur.1.r₃ v = cur.2.getD 1 0 := by
                split_ifs at ih_reg
                exact ih_reg
              have hlt_rad : (insertDesc (res.1 + 1) cur.2).getD 0 0 < T.radius.toNat :=
                mem_sortedChildReaches_lt_toNat_radius hT hc hvc hhead_in_sorted
              have hx_lt_rad : res.1 + 1 < T.radius.toNat := by
                have hmem_x : res.1 + 1 ∈ insertDesc (res.1 + 1) cur.2 :=
                  (perm_insertDesc _ _).mem_iff.mpr List.mem_cons_self
                exact mem_sortedChildReaches_lt_toNat_radius hT hc hvc
                  (hperm_all.mem_iff.mpr (List.mem_append_left _ hmem_x))
              rw [hr1_v, hr2_v, hr3_v, hr1_eq, hr2_eq, hr3_eq,
                topThreeInsert_of_le_first (by omega),
                topTwoInsert_eq_getD_insertDesc ih_list.1 (res.1 + 1)]
              exact ⟨rfl, rfl, rfl⟩
            · obtain ⟨hr1_eq, hr2_eq, hr3_eq⟩ :
                  cur.1.r₁ v = cur.2.getD 0 0 ∧
                  cur.1.r₂ v = cur.2.getD 1 0 ∧
                  cur.1.r₃ v = cur.2.getD 2 0 := by
                simp only [hvc, ↓reduceIte] at ih_reg
                exact ih_reg
              rw [hr1_v, hr2_v, hr3_v, hr1_eq, hr2_eq, hr3_eq,
                topThreeInsert_eq_getD_insertDesc ih_list.1 (res.1 + 1)]
              exact ⟨rfl, rfl, rfl⟩
          · have hfilter_ins :
                ((pre ++ [u]).toFinset.filter (fun w ↦ hT.IsChild c v w)) =
                  insert u (pre.toFinset.filter (fun w ↦ hT.IsChild c v w)) := by
              ext w
              simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty,
                or_false]
              constructor
              · rintro ⟨hw | rfl, hch⟩
                · exact Or.inr ⟨hw, hch⟩
                · exact Or.inl rfl
              · rintro (rfl | ⟨hw, hch⟩)
                · exact ⟨Or.inr rfl, huch⟩
                · exact ⟨Or.inl hw, hch⟩
            have hu_not_filter : u ∉ pre.toFinset.filter (fun w ↦ hT.IsChild c v w) := by
              simp [hu_not_pre]
            rw [List.length_append, List.length_singleton, hfilter_ins,
              Finset.sum_insert hu_not_filter]
            dsimp only [cur'] at hrec_steps
            omega
        · have hu_vis : cur.1.visited u = true := hu_vis_iff.mpr huch
          dsimp only [stepFn]
          simp only [hu_vis, ↓reduceIte]
          refine ⟨?_, ?_, ih_out, ?_, ?_, ?_, ?_⟩
          · rintro x (rfl | ⟨w, hw, hw_ch, hw_anc⟩)
            · exact ih_vis_in x (Or.inl rfl)
            · rw [List.mem_append, List.mem_singleton] at hw
              rcases hw with hw_pre | rfl
              · exact ih_vis_in x (Or.inr ⟨w, hw_pre, hw_ch, hw_anc⟩)
              · exact (huch hw_ch).elim
          · intro x hxv hx_not
            exact ih_vis_out x hxv fun w hw hw_ch ↦
              hx_not w (List.mem_append_left _ hw) hw_ch
          · intro w hw hw_ch x hx
            rw [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw_pre | rfl
            · exact ih_sub w hw_pre hw_ch x hx
            · exact (huch hw_ch).elim
          · refine ⟨ih_list.1, ?_⟩
            rw [ih_list.2, List.filter_append, List.filter_cons_of_neg (by simp [huch]),
              List.filter_nil, List.append_nil]
          · exact ih_reg
          · have hfilter_eq :
                ((pre ++ [u]).toFinset.filter (fun w ↦ hT.IsChild c v w)) =
                  pre.toFinset.filter (fun w ↦ hT.IsChild c v w) := by
              ext w
              simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty,
                or_false]
              constructor
              · rintro ⟨hw | rfl, hch⟩
                · exact ⟨hw, hch⟩
                · exact (huch hch).elim
              · rintro ⟨hw, hch⟩; exact ⟨Or.inl hw, hch⟩
            rw [List.length_append, List.length_singleton, hfilter_eq]
            omega
    obtain ⟨hvis_in_all, hvis_out_all, hout_all, hsub_all, hlist_all, hreg_all, hsteps_all⟩ :=
      hfold_inv (A.adj v) [] (by simp)
    have hperm_children : ((A.adj v).foldl stepFn (st₀, [])).2 = sortedChildReaches hT c v := by
      classical
      let S := (Set.toFinite (hT.children c v)).toFinset
      have hnodup_f : ((A.adj v).filter (fun u ↦ decide (hT.IsChild c v u))).Nodup :=
        (hA.nodup v).filter _
      have hfin_eq : S.val =
          ((A.adj v).filter (fun u ↦ decide (hT.IsChild c v u)) : Multiset (Fin n)) := by
        rw [← List.dedup_eq_self.mpr hnodup_f]
        change S.val = ((A.adj v).filter (fun u ↦ decide (hT.IsChild c v u))).toFinset.val
        congr 1
        ext u
        simp only [S, Set.Finite.mem_toFinset, hT.mem_children_iff, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq]
        exact ⟨fun hch ↦ ⟨(hA.mem_adj_iff v u).mpr hch.adj, hch⟩, fun h ↦ h.2⟩
      have hperm : ((A.adj v).foldl stepFn (st₀, [])).2.Perm (sortedChildReaches hT c v) := by
        rw [← Multiset.coe_eq_coe, hlist_all.2, coe_sortedChildReaches, hfin_eq]
      exact hperm.eq_of_pairwise' hlist_all.1 (sortedChildReaches_pairwise_ge hT c v)
    have hfold_fst : (A.adj v).foldl (algHeightNeighborStep A c fuel v) st₀ =
        ((A.adj v).foldl stepFn (st₀, [])).1 := by
      suffices ∀ (L : List (Fin n)) (p : DfsHeightState n × List ℕ),
          L.foldl (algHeightNeighborStep A c fuel v) p.1 = (L.foldl stepFn p).1 from
        this (A.adj v) (st₀, [])
      intro L
      induction L with
      | nil => intro p; rfl
      | cons u us ihL =>
        intro p
        simp only [List.foldl_cons]
        have hstep1 : algHeightNeighborStep A c fuel v p.1 u = (stepFn p u).1 := by
          rw [algHeightNeighborStep]
          dsimp only [stepFn]
          split_ifs <;> rfl
        rw [hstep1]
        exact ihL (stepFn p u)
    rw [hfold_fst]
    set fin := (A.adj v).foldl stepFn (st₀, [])
    have hv_reg :
        fin.1.r₁ v = (if v ≠ c then T.radius.toNat else nthCompReach T v 1) ∧
        fin.1.r₂ v = nthCompReach T v 2 ∧
        fin.1.r₃ v = nthCompReach T v 3 := by
      rw [hperm_children] at hreg_all
      split_ifs at hreg_all with hvc
      · obtain ⟨hr1, hr2, hr3⟩ := hreg_all
        have : Nontrivial (Fin n) := ⟨v, c, hvc⟩
        rw [hr1, hr2, hr3, ite_eq_left_of_eq_true _ _ (eq_true hvc),
          ← nthCompReach_add_two_of_mem_center_ne hT hc hvc 0,
          ← nthCompReach_add_two_of_mem_center_ne hT hc hvc 1]
        exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨hr1, hr2, hr3⟩ := hreg_all
        have hvc' : v = c := not_not.mp hvc
        subst hvc'
        rw [hr1, hr2, hr3, ite_eq_right_of_eq_false _ _ (eq_false (not_not_intro rfl)),
          ← nthCompReach_root_eq_getD hT v 1,
          ← nthCompReach_root_eq_getD hT v 2, ← nthCompReach_root_eq_getD hT v 3]
        exact ⟨rfl, rfl, rfl⟩
    have hret : (if v ≠ c then fin.1.r₂ v else fin.1.r₁ v) = subtreeHeight hT c v := by
      rw [subtreeHeight_eq_nthCompReach hT hc v]
      classical
      split_ifs with hvc
      · exact hv_reg.2.1
      · exact hv_reg.1.trans (ite_eq_right_of_eq_false _ _ (eq_false hvc))
    refine ⟨hret, ?_, ?_, hout_all, ?_, ?_⟩
    · intro x hxv_anc
      by_cases hxv : x = v
      · exact hvis_in_all x (Or.inl hxv)
      · obtain ⟨w, hw_ch, hw_mem⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hxv_anc, hxv⟩).exists
        exact hvis_in_all x (Or.inr ⟨w, (hA.mem_adj_iff v w).mpr hw_ch.adj, hw_ch, hw_mem⟩)
    · intro x hx_not_anc
      have hxv : x ≠ v := fun h ↦ hx_not_anc (h ▸ hT.isAncestor_refl c v)
      have hx_not_ch : ∀ w ∈ A.adj v, hT.IsChild c v w → ¬ hT.IsAncestor c w x :=
        fun _ _ hw_ch hw_anc ↦ hx_not_anc (hpart hw_ch hw_anc)
      exact hvis_out_all x hxv hx_not_ch
    · intro x hx
      by_cases hxv : x = v
      · subst hxv; exact hv_reg
      · obtain ⟨w, hw_ch, hw_mem⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hx, hxv⟩).exists
        exact hsub_all w ((hA.mem_adj_iff v w).mpr hw_ch.adj) hw_ch x hw_mem
    · classical
      let S := (Set.toFinite (hT.children c v)).toFinset
      have hfilter_eq : (A.adj v).toFinset.filter (fun u ↦ hT.IsChild c v u) = S := by
        ext u
        simp only [Finset.mem_filter, List.mem_toFinset, S, Set.Finite.mem_toFinset,
          hT.mem_children_iff]
        exact ⟨fun h ↦ h.2, fun hch ↦ ⟨(hA.mem_adj_iff v u).mpr hch.adj, hch⟩⟩
      have hsec_eq : (Set.toFinite (hT.sector c v)).toFinset =
          insert v (S.biUnion fun u ↦ (Set.toFinite (hT.sector c u)).toFinset) := by
        ext x
        simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_biUnion, S]
        rw [hT.sector_eq_insert_biUnion_children c v]
        simp
      have hv_not_biUnion : v ∉ S.biUnion (fun u ↦ (Set.toFinite (hT.sector c u)).toFinset) := by
        simp only [Finset.mem_biUnion, S, Set.Finite.mem_toFinset, hT.mem_children_iff, not_exists,
          not_and]
        intro u hch hanc
        exact hnot_v hch hanc
      have hdisj_biUnion : (S : Set (Fin n)).PairwiseDisjoint
          (fun u ↦ (Set.toFinite (hT.sector c u)).toFinset) := by
        intro u₁ hu₁ u₂ hu₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have hu₁' : hT.IsChild c v u₁ :=
          (hT.mem_children_iff).mp ((Set.Finite.mem_toFinset _).mp hu₁)
        have hu₂' : hT.IsChild c v u₂ :=
          (hT.mem_children_iff).mp ((Set.Finite.mem_toFinset _).mp hu₂)
        exact hdisj hu₁' hu₂' hne ((Set.Finite.mem_toFinset _).mp hx₁)
          ((Set.Finite.mem_toFinset _).mp hx₂)
      rw [hfilter_eq] at hsteps_all
      rw [hsec_eq, Finset.sum_insert hv_not_biUnion, Finset.sum_biUnion hdisj_biUnion]
      omega

/-- Correctness and linear step bound of `algHeight A c v st` at an arbitrary vertex `v : Fin n`
of a tree `T` rooted at `c ∈ T.center`: whenever every vertex in `hT.sector c v` is initially
unvisited with standard initial reach registers and (when `v ≠ c`) `hT.treeParent c v` is already
marked visited, `algHeight A c v st` returns `subtreeHeight hT c v`, populates
`R₂(x) = nthCompReach T x 2` and `R₃(x) = nthCompReach T x 3 = triodSizeVertex T x` for every
`x ∈ hT.sector c v`, preserves all registers outside `hT.sector c v`, and performs at most
`2 * (n - 1)` additional neighbor inspections. -/
theorem algHeight_vertex_spec {n : ℕ} {A : SimpleGraph.AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) {c : Fin n} (hc : c ∈ T.center)
    (v : Fin n) (st : DfsHeightState n)
    (hunvis : ∀ x ∈ hT.sector c v, st.visited x = false)
    (hpar : v ≠ c → st.visited (hT.treeParent c v) = true)
    (hr₁ : ∀ x ∈ hT.sector c v, st.r₁ x = if x ≠ c then T.radius.toNat else 0)
    (hr₂ : ∀ x ∈ hT.sector c v, st.r₂ x = 0)
    (hr₃ : ∀ x ∈ hT.sector c v, st.r₃ x = 0) :
    let res := algHeight A c v st
    res.1 = subtreeHeight hT c v ∧
    (∀ x ∈ hT.sector c v,
      res.2.r₁ x = (if x ≠ c then T.radius.toNat else nthCompReach T x 1) ∧
      res.2.r₂ x = nthCompReach T x 2 ∧
      res.2.r₃ x = nthCompReach T x 3 ∧
      res.2.r₃ x = triodSizeVertex T x) ∧
    (∀ x ∉ hT.sector c v,
      res.2.visited x = st.visited x ∧
      res.2.r₁ x = st.r₁ x ∧ res.2.r₂ x = st.r₂ x ∧ res.2.r₃ x = st.r₃ x) ∧
    res.2.steps ≤ st.steps + 2 * (n - 1) := by
  have hcnt : unvisitedCount st.visited ≤ n := by
    rw [unvisitedCount]
    exact (Finset.card_le_univ _).trans (by simp)
  have hpar_adj : ∀ u : Fin n, u ∈ A.adj v → ¬ hT.IsAncestor c v u → st.visited u = true := by
    intro u hu_adj hnot_anc
    have hadj : T.Adj v u := (hA.mem_adj_iff v u).mp hu_adj
    rcases (hT.adj_iff_isChild_or_isChild (o := c)).mp hadj with hch_vu | hch_uv
    · exact (hnot_anc hch_vu.isAncestor).elim
    · have hvc : v ≠ c := hch_uv.ne_root
      have hp : hT.treeParent c v = u := (hT.treeParent_eq_iff hvc).mpr hch_uv
      exact hp ▸ hpar hvc
  obtain ⟨h1, -, hvis_out, hreg_out, h4, h5⟩ := algHeightAux_spec_induction hA hT hc n v st hcnt
    (fun x hx ↦ hunvis x (hT.mem_sector_iff.mpr hx))
    hpar_adj
    (fun x hx ↦ hr₁ x (hT.mem_sector_iff.mpr hx))
    (fun x hx ↦ hr₂ x (hT.mem_sector_iff.mpr hx))
    (fun x hx ↦ hr₃ x (hT.mem_sector_iff.mpr hx))
  refine ⟨h1, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hr1x, hr2x, hr3x⟩ := h4 x (hT.mem_sector_iff.mp hx)
    exact ⟨hr1x, hr2x, hr3x, hr3x.trans (triodSizeVertex_eq_nthCompReach_three hT x).symm⟩
  · have hnot : ¬ hT.IsAncestor c v x := mt hT.mem_sector_iff.mpr hx
    exact ⟨hvis_out x hnot, hreg_out x hnot⟩
  · calc (algHeight A c v st).2.steps
        ≤ st.steps + ∑ x ∈ (Set.toFinite (hT.sector c v)).toFinset, (A.adj x).length := h5
      _ ≤ st.steps + ∑ x : Fin n, (A.adj x).length :=
          Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
      _ = st.steps + 2 * (n - 1) := by rw [hA.sum_adj_length_of_isTree hT]

/-- Correctness and linear step bound of `algHeight A c c`: when initialized on a tree `T` rooted
at a central vertex `c ∈ T.center`, `algHeight A c c` returns `subtreeHeight hT c c`, populates
`R₁(c) = nthCompReach T c 1`, `R₂(v) = nthCompReach T v 2`, and
`R₃(v) = nthCompReach T v 3 = triodSizeVertex T v` for every vertex `v`, and performs at most
`2 * (n - 1)` neighbor inspections. -/
theorem algHeight_spec {n : ℕ} {A : SimpleGraph.AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) {c : Fin n} (hc : c ∈ T.center) :
    let res := algHeight A c c (initialDfsState n c T.radius.toNat)
    res.1 = subtreeHeight hT c c ∧
    res.2.r₁ c = nthCompReach T c 1 ∧
    (∀ v : Fin n,
      res.2.r₂ v = nthCompReach T v 2 ∧
      res.2.r₃ v = nthCompReach T v 3 ∧
      res.2.r₃ v = triodSizeVertex T v) ∧
    res.2.steps ≤ 2 * (n - 1) := by
  obtain ⟨h1, hsec, -, hsteps⟩ := algHeight_vertex_spec hA hT hc c
    (initialDfsState n c T.radius.toNat)
    (fun _ _ ↦ rfl) (fun hne ↦ (hne rfl).elim)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  refine ⟨h1, ?_, fun v ↦ ?_, by simpa [initialDfsState] using hsteps⟩
  · obtain ⟨hr1, -, -, -⟩ := hsec c (hT.self_mem_sector c c)
    exact hr1.trans (ite_eq_right_of_eq_false _ _ (eq_false (not_not_intro rfl)))
  · obtain ⟨-, hr2, hr3, htri⟩ := hsec v (hT.mem_sector_iff.mpr (hT.isAncestor_root c v))
    exact ⟨hr2, hr3, htri⟩

/-- The DFS subtree-height traversal from a central root `c` inspects at most `2 * (n - 1)`
adjacency-list entries. -/
theorem algHeight_steps_le {n : ℕ} {A : SimpleGraph.AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) {c : Fin n} (hc : c ∈ T.center) :
    (algHeight A c c (initialDfsState n c T.radius.toNat)).2.steps ≤ 2 * (n - 1) :=
  (algHeight_spec hA hT hc).2.2.2

end AlgHeight

/-! ### 2. Linear-Time Strong Vertex Span Algorithm (Algorithm 2) -/

section AlgSpan

/-- Checks in `n` steps whether every vertex in an adjacency-list graph on `Fin n` has degree at
most `2`. -/
def isPathAdjList {n : ℕ} (A : SimpleGraph.AdjListGraph n) : Bool × ℕ :=
  ((List.finRange n).all fun u ↦ (A.adj u).length ≤ 2, n)

/-- On any adjacency-list tree `A` representing `T`, `isPathAdjList A` returns `(true, n)` if and
only if `T` is a path graph. -/
theorem isPathAdjList_spec {n : ℕ} {A : SimpleGraph.AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) :
    ((isPathAdjList A).1 = true ↔ IsPathGraph T) ∧ (isPathAdjList A).2 = n := by
  classical
  refine ⟨?_, rfl⟩
  simp only [isPathAdjList, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    hA.length_adj_eq_degree, isPathGraph_iff_forall_degree_le_two hT]

/-- Computes a central vertex `c ∈ T.center` and `rad(T) = T.radius.toNat` in linear time using
two-sweep BFS diameter and two BFS distance tables, returning `(c, rad, steps)`. -/
def findTreeCenterAndRadius {n : ℕ} [NeZero n] (A : SimpleGraph.AdjListGraph n) :
    Fin n × ℕ × ℕ :=
  let r₀ : Fin n := 0
  let diamRes := SimpleGraph.twoSweepTreeDiam A r₀
  let a := diamRes.1
  let b := diamRes.2.1
  let d := diamRes.2.2.1
  let bfsA := SimpleGraph.adjListBfs A a
  let bfsB := SimpleGraph.adjListBfs A b
  let c : Fin n :=
    ((List.finRange n).find? fun v ↦
      decide ((bfsA.1 v).getD 0 = d / 2 ∧ (bfsB.1 v).getD 0 = (d + 1) / 2)).getD r₀
  (c, (d + 1) / 2, diamRes.2.2.2 + bfsA.2.2 + bfsB.2.2 + n)

private lemma dist_getVert_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (a b : V) {k : ℕ} (hk : k ≤ (hT.uniquePath a b).length) :
    T.dist a ((hT.uniquePath a b).getVert k) = k := by
  let p := hT.uniquePath a b
  have htake_path : (p.take k).IsPath := (hT.uniquePath_isPath a b).take k
  have htake_eq : p.take k = hT.uniquePath a (p.getVert k) :=
    hT.uniquePath_eq_of_isPath htake_path
  rw [← hT.uniquePath_length_eq_dist, ← htake_eq, SimpleGraph.Walk.take_length, Nat.min_eq_left hk]

/-- Correctness and linear step bound for `findTreeCenterAndRadius`: on any adjacency-list tree `A`
representing `T`, it returns `(c, rad, steps)` with `c ∈ T.center`, `rad = T.radius.toNat`, and
`steps ≤ 9 * n`. -/
theorem findTreeCenterAndRadius_spec {n : ℕ} [NeZero n] {A : SimpleGraph.AdjListGraph n}
    {T : SimpleGraph (Fin n)} (hA : A.Represents T) (hT : T.IsTree) :
    let res := findTreeCenterAndRadius A
    res.1 ∈ T.center ∧ res.2.1 = T.radius.toNat ∧ res.2.2 ≤ 9 * n := by
  dsimp only [findTreeCenterAndRadius]
  set r₀ : Fin n := 0
  obtain ⟨hdiam, hab, hs_diam⟩ := SimpleGraph.twoSweepTreeDiam_spec hA hT r₀
  set a := (SimpleGraph.twoSweepTreeDiam A r₀).1
  set b := (SimpleGraph.twoSweepTreeDiam A r₀).2.1
  set d := (SimpleGraph.twoSweepTreeDiam A r₀).2.2.1
  have hbfsA_dist : ∀ v : Fin n, ((SimpleGraph.adjListBfs A a).1 v).getD 0 = T.dist a v :=
    fun v ↦ by
      rw [SimpleGraph.adjListBfs_dist_eq hA hT.connected a v, Option.getD_some]
  have hbfsB_dist : ∀ v : Fin n, ((SimpleGraph.adjListBfs A b).1 v).getD 0 = T.dist b v :=
    fun v ↦ by
      rw [SimpleGraph.adjListBfs_dist_eq hA hT.connected b v, Option.getD_some]
  let p := hT.uniquePath a b
  have hp_len : p.length = T.diam := (hT.uniquePath_length_eq_dist a b).trans hab
  dsimp only [p] at hp_len
  let v₀ : Fin n := p.getVert (T.diam / 2)
  have hv₀_supp : v₀ ∈ p.support := SimpleGraph.Walk.getVert_mem_support p (T.diam / 2)
  have hv₀_da : T.dist a v₀ = T.diam / 2 :=
    dist_getVert_uniquePath hT a b (by omega)
  have hv₀_add : T.dist a v₀ + T.dist v₀ b = T.diam :=
    (hT.dist_add_dist_eq_of_mem_uniquePath_support hv₀_supp).trans hab
  have hv₀_db : T.dist b v₀ = (T.diam + 1) / 2 := by
    rw [SimpleGraph.dist_comm]; omega
  let pred : Fin n → Bool := fun v ↦
    decide (((SimpleGraph.adjListBfs A a).1 v).getD 0 = d / 2 ∧
      ((SimpleGraph.adjListBfs A b).1 v).getD 0 = (d + 1) / 2)
  have hv₀_pred : pred v₀ = true := by
    simp only [pred, decide_eq_true_eq, hbfsA_dist, hbfsB_dist, hdiam]
    exact ⟨hv₀_da, hv₀_db⟩
  obtain ⟨c, hc_find⟩ :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨v₀, List.mem_finRange v₀, hv₀_pred⟩)
  have hc_pred : pred c = true := List.find?_some hc_find
  rw [hc_find, Option.getD_some]
  simp only [pred, decide_eq_true_eq, hbfsA_dist, hbfsB_dist, hdiam] at hc_pred
  have hc_add : T.dist a c + T.dist c b = T.dist a b := by
    rw [SimpleGraph.dist_comm (u := c) (v := b), hab]; omega
  have hc_supp : c ∈ p.support :=
    (hT.isAncestor_def a c b).mp (hT.isAncestor_iff_dist_add_dist_eq.mpr hc_add)
  obtain ⟨k, hk_eq, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hc_supp
  have hdk : T.dist a c = k := by
    rw [← hk_eq]; exact dist_getVert_uniquePath hT a b hk_le
  have hc_eq_v₀ : c = v₀ := by
    rw [← hk_eq]; dsimp only [v₀]; congr 1; omega
  have hc_center : c ∈ T.center := by
    rw [hc_eq_v₀]
    rcases Nat.mod_two_eq_zero_or_one T.diam with heven | hodd
    · rw [center_eq_singleton_of_diam_even hT hab heven]; exact Set.mem_singleton _
    · obtain ⟨-, hpair⟩ := center_eq_pair_of_diam_odd hT hab hodd
      rw [hpair]; exact Set.mem_insert _ _
  have hrad : (d + 1) / 2 = T.radius.toNat := by
    rw [hdiam, toNat_radius_eq_diam_add_one_div_two hT]
  have hsA : (SimpleGraph.adjListBfs A a).2.2 ≤ 2 * (n - 1) :=
    (SimpleGraph.adjListBfs_steps_le hA a).trans_eq (hA.sum_adj_length_of_isTree hT)
  have hsB : (SimpleGraph.adjListBfs A b).2.2 ≤ 2 * (n - 1) :=
    (SimpleGraph.adjListBfs_steps_le hA b).trans_eq (hA.sum_adj_length_of_isTree hT)
  exact ⟨hc_center, hrad, by omega⟩

/-- Linear-time algorithm computing the strong vertex span of an adjacency-list tree `A` on
`Fin n`, returning `(span, steps)`. -/
def algStrongVertexSpan {n : ℕ} (A : SimpleGraph.AdjListGraph n) : ℕ × ℕ :=
  match n, A with
  | 0, _ => (0, 1)
  | 1, _ => (0, 1)
  | m + 2, A =>
    let pathRes := isPathAdjList A
    if pathRes.1 then
      (1, 1 + pathRes.2)
    else
      let cr := findTreeCenterAndRadius A
      let c := cr.1
      let rad := cr.2.1
      let st₀ := initialDfsState (m + 2) c rad
      let dfsRes := algHeight A c c st₀
      let span := (List.finRange (m + 2)).foldl (fun acc v ↦ max acc (dfsRes.2.r₃ v)) 0
      (span, 1 + pathRes.2 + cr.2.2 + (m + 2) + dfsRes.2.steps + (m + 2))

private lemma foldl_max_eq_csSup {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc v ↦ max acc (f v)) 0 = sSup (Set.range f) := by
  have hle_all : ∀ v : Fin n, f v ≤ (List.finRange n).foldl (fun acc x ↦ max acc (f x)) 0 := by
    suffices ∀ (L : List (Fin n)) (init : ℕ),
        init ≤ L.foldl (fun acc x ↦ max acc (f x)) init ∧
        ∀ v ∈ L, f v ≤ L.foldl (fun acc x ↦ max acc (f x)) init from
      fun v ↦ (this (List.finRange n) 0).2 v (List.mem_finRange v)
    intro L
    induction L with
    | nil => intro init; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
    | cons u us ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (f u))
      refine ⟨(le_max_left _ _).trans h1, fun v hv ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact (le_max_right _ _).trans h1
      · exact h2 v hv'
  have hfold_le : (List.finRange n).foldl (fun acc x ↦ max acc (f x)) 0 ≤ sSup (Set.range f) := by
    suffices ∀ (L : List (Fin n)) (init : ℕ), init ≤ sSup (Set.range f) →
        L.foldl (fun acc x ↦ max acc (f x)) init ≤ sSup (Set.range f) from
      this (List.finRange n) 0 (Nat.zero_le _)
    intro L
    induction L with
    | nil => intro init hinit; exact hinit
    | cons u us ih =>
      intro init hinit
      simp only [List.foldl_cons]
      refine ih (max init (f u)) (max_le hinit ?_)
      exact le_csSup (Set.finite_range f).bddAbove ⟨u, rfl⟩
  have hne : (Set.range f).Nonempty := ⟨f ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
  exact le_antisymm hfold_le (csSup_le hne (by rintro _ ⟨v, rfl⟩; exact hle_all v))

/-- Correctness and linear step bound of `algStrongVertexSpan`: on any adjacency-list tree `A`
representing `T : SimpleGraph (Fin n)`, `algStrongVertexSpan A` returns
`(T.strongVertexSpan, steps)` with `steps ≤ 14 * n + 1`. -/
theorem algStrongVertexSpan_spec {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {T : SimpleGraph (Fin n)} (hA : A.Represents T) (hT : T.IsTree) :
    let res := algStrongVertexSpan A
    res.1 = T.strongVertexSpan ∧ res.2 ≤ 14 * n + 1 := by
  rcases n with _ | _ | m
  · exact ⟨(strongVertexSpan_eq_zero_of_subsingleton T).symm, by simp [algStrongVertexSpan]⟩
  · have : Subsingleton (Fin 1) := inferInstance
    exact ⟨(strongVertexSpan_eq_zero_of_subsingleton T).symm, by simp [algStrongVertexSpan]⟩
  · dsimp only [algStrongVertexSpan]
    split_ifs with hpath
    · have hP : IsPathGraph T := (isPathAdjList_spec hA hT).1.mp hpath
      have hs : (isPathAdjList A).2 = m + 2 := (isPathAdjList_spec hA hT).2
      have : Nontrivial (Fin (m + 2)) := ⟨0, 1, Fin.ne_of_val_ne (by simp)⟩
      exact ⟨(strongVertexSpan_eq_one_of_isPathGraph hP).symm, by omega⟩
    · have hnp : ¬ IsPathGraph T := fun hP ↦ hpath ((isPathAdjList_spec hA hT).1.mpr hP)
      have hs_path : (isPathAdjList A).2 = m + 2 := (isPathAdjList_spec hA hT).2
      obtain ⟨hc, hrad, hs_cr⟩ := findTreeCenterAndRadius_spec hA hT
      set c := (findTreeCenterAndRadius A).1
      set rad := (findTreeCenterAndRadius A).2.1
      have hrad_eq : rad = T.radius.toNat := hrad
      rw [hrad_eq]
      obtain ⟨-, -, hr_all, hs_dfs⟩ := algHeight_spec hA hT hc
      have hfold : (List.finRange (m + 2)).foldl
          (fun acc v ↦
            max acc ((algHeight A c c (initialDfsState (m + 2) c T.radius.toNat)).2.r₃ v)) 0 =
          triodSize T := by
        rw [foldl_max_eq_csSup (by omega : 0 < m + 2), triodSize_def]
        congr 2; funext v; exact (hr_all v).2.2
      have hs_dfs' : (algHeight A c c (initialDfsState (m + 2) c T.radius.toNat)).2.steps ≤
          2 * (m + 2 - 1) := hs_dfs
      exact ⟨hfold.trans (strongVertexSpan_eq_triodSize_of_not_isPathGraph hT hnp).symm, by omega⟩

end AlgSpan

/-! ### 3. Executable Algorithm Witnesses -/

section AlgorithmWitnesses

/-- Executable check on `SimpleGraph.pathGraphAdjList 4`: `algStrongVertexSpan` returns
strong vertex span `1` in `5` steps. -/
theorem algStrongVertexSpan_pathGraph_four :
    algStrongVertexSpan (SimpleGraph.pathGraphAdjList 4) = (1, 5) := by
  decide

/-- Adjacency-list representation of the 7-vertex subdivided star $S(K_{1,3})$ with center `0`,
internal degree-2 vertices `1, 2, 3`, and leaves `4, 5, 6` (triod size `2`). -/
def subdividedStarSevenAdjList : SimpleGraph.AdjListGraph 7 where
  adj
    | 0 => [1, 2, 3]
    | 1 => [0, 4]
    | 2 => [0, 5]
    | 3 => [0, 6]
    | 4 => [1]
    | 5 => [2]
    | 6 => [3]

private theorem findTreeCenterAndRadius_subdividedStarSeven :
    findTreeCenterAndRadius subdividedStarSevenAdjList = (0, 2, 55) := by
  decide

/-- Executable check on `subdividedStarSevenAdjList`: `algStrongVertexSpan` returns strong vertex
span `2` in `89` steps. -/
theorem algStrongVertexSpan_subdividedStarSeven :
    algStrongVertexSpan subdividedStarSevenAdjList = (2, 89) := by
  dsimp only [algStrongVertexSpan]
  rw [findTreeCenterAndRadius_subdividedStarSeven]
  simp only [algHeight, algHeightAux.eq_1, algHeightAux.eq_2, algHeightNeighborStep.eq_1,
    initialDfsState, isPathAdjList, subdividedStarSevenAdjList, topThreeInsert,
    Function.update, List.foldl, List.finRange]
  decide

end AlgorithmWitnesses

end Papers.arxiv_2412_03266
