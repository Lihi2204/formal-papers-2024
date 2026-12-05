module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVDFPT
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Phase 2 Disjoint UCVD and Unified `O*(2^k)` State Machine (`arXiv:2404.10023`, §2.2)

This module completes the mathematical correctness proof of the `O*(2^k)` algorithm for `UCVD`
(Theorem `\ref{FPTevd}`):
1. `disjointUCVDCheck`: reduces Disjoint UCVD (given a CVD partition `A ⊔ B` with `G[B]` cluster)
   to square bipartite perfect matching (`Cslib.Complexity.BipartitePerfectMatching.decider`),
   including the no-`A`-neighbor filter on dummy rows.
2. `ucvdMaskSplit`: enumerates all `2^|X|` partitions `(X_in, X_out)` of a vertex list `X`.
3. `ucvdFPTStep` & `ucvdFPTDecider`: schedules Iterative Compression (Phase 1, `n * 2^(k + 1)`
   steps) followed by Disjoint UCVD (Phase 2, `2^(k + 1)` steps) in a single `(n + 1) * 2^(k + 1)`
   iteration loop and proves `ucvdFPTDecider x = true ↔ x ∈ UCVD`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity

/-! ### Phase 2: Disjoint UCVD via Bipartite Perfect Matching -/

/-- Entry `(i, j)` of the `q × q` padded bipartite matching matrix for Disjoint UCVD with target
clique size `c` and `pTot` total cliques. -/
@[expose] def disjointUCVDEntry (G GA GB : Graph) (A smallA repsB : List ℕ)
    (c pNeed i j : ℕ) : Bool :=
  let rB := repsB.getD j 0
  if i < smallA.length then
    let rA := smallA.getD i 0
    decide (c - (clOf GA rA).length ≤ cntType G GA GB A rA rB)
  else if i < pNeed then
    decide (c ≤ cntNone G A GB rB)
  else
    true

/-- Row-major `q × q` boolean adjacency word for Disjoint UCVD at target `(c, pTot)`. -/
@[expose] def disjointUCVDMatrix (G : Graph) (A : List ℕ) (c pTot : ℕ) : List Bool :=
  let B := G.vertices.filter fun v => !A.contains v
  let GA := inducedSubgraphList G A
  let GB := inducedSubgraphList G B
  let repsA := repsOf GA
  let repsB := repsOf GB
  let smallA := repsA.filter fun rA => decide ((clOf GA rA).length < c)
  let fullA := repsA.filter fun rA => decide ((clOf GA rA).length = c)
  let pNeed := pTot - fullA.length
  let q := repsB.length
  (List.range q).flatMap fun i =>
    (List.range q).map fun j => disjointUCVDEntry G GA GB A smallA repsB c pNeed i j

/-- Disjoint UCVD check for fixed `(c, pTot)`. -/
@[expose] def disjointUCVDCheckAt (G : Graph) (A : List ℕ) (kRem c pTot : ℕ) : Bool :=
  let B := G.vertices.filter fun v => !A.contains v
  let GA := inducedSubgraphList G A
  let GB := inducedSubgraphList G B
  let repsA := repsOf GA
  let repsB := repsOf GB
  let fullA := repsA.filter fun rA => decide ((clOf GA rA).length = c)
  decide (pTot * c ≤ G.vertices.length) &&
    decide (G.vertices.length ≤ pTot * c + kRem) &&
    repsA.all (fun rA => decide ((clOf GA rA).length ≤ c)) &&
    decide (repsA.length ≤ pTot) &&
    decide (pTot - fullA.length ≤ repsB.length) &&
    BipartitePerfectMatching.decider (disjointUCVDMatrix G A c pTot)

/-- Executable Disjoint UCVD solver: decides whether there exists `Y ⊆ V(G) \ A` with `|Y| ≤ kRem`
such that `G - Y` is a uniform cluster graph. -/
@[expose] def disjointUCVDCheck (G : Graph) (A : List ℕ) (kRem : ℕ) : Bool :=
  if A.isEmpty && decide (G.vertices.length ≤ kRem) then
    true
  else if !isClusterBool (inducedSubgraphList G A) then
    false
  else
    (List.range G.vertices.length).any fun c0 =>
      (List.range G.vertices.length).any fun p0 =>
        disjointUCVDCheckAt G A kRem (c0 + 1) (p0 + 1)

theorem flatMap_range_map_length {α : Type*} (q : ℕ) (f : ℕ → ℕ → α) :
    ((List.range q).flatMap fun i => (List.range q).map fun j => f i j).length = q * q := by
  rw [List.length_flatMap]
  have hmap : ((List.range q).map fun i => ((List.range q).map (f i)).length) =
      List.replicate q q := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem flatMap_range_map_getD (q : ℕ) (f : ℕ → ℕ → Bool) {i j : ℕ} (hi : i < q) (hj : j < q) :
    ((List.range q).flatMap fun a => (List.range q).map fun b => f a b).getD (j + q * i) false =
      f i j := by
  have hrec : ∀ (m : ℕ) (g : ℕ → ℕ → Bool) (a b : ℕ), a < m → b < q →
      ((List.range m).flatMap fun x => (List.range q).map fun y => g x y).getD (b + q * a) false =
        g a b := by
    intro m
    induction m with
    | zero => intro _ _ _ ha; omega
    | succ m ih =>
      intro g a b ha hb
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen : ((List.range m).flatMap fun x => (List.range q).map fun y => g x y).length =
          m * q := by
        rw [List.length_flatMap]
        have hm : ((List.range m).map fun x => ((List.range q).map (g x)).length) =
            List.replicate m q := List.ext_getElem (by simp) fun _ _ _ => by simp
        rw [hm, List.sum_replicate, smul_eq_mul]
      by_cases ham : a < m
      · have hlt : b + q * a < ((List.range m).flatMap fun x =>
            (List.range q).map fun y => g x y).length := by
          rw [hlen]; nlinarith
        rw [getD_eq_getElem_of_lt _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hlt]
        have := ih g a b ham hb
        rwa [getD_eq_getElem_of_lt _ _ hlt] at this
      · have haeq : a = m := by omega
        subst a
        have hge : ((List.range m).flatMap fun x =>
            (List.range q).map fun y => g x y).length ≤ b + q * m := by
          rw [hlen]; nlinarith
        have hlt2 : b + q * m < (((List.range m).flatMap fun x =>
            (List.range q).map fun y => g x y) ++
            (List.range q).map fun y => g m y).length := by
          rw [List.length_append, hlen, List.length_map, List.length_range]; nlinarith
        rw [getD_eq_getElem_of_lt _ _ hlt2, List.getElem_append_right hge]
        have hsub : b + q * m - ((List.range m).flatMap fun x =>
            (List.range q).map fun y => g x y).length = b := by
          rw [hlen, Nat.mul_comm m q]; omega
        simp only [List.getElem_map, List.getElem_range, hsub]
  exact hrec q f i j hi hj

/-- Extending an injection `f : Fin m → Fin q` (`m ≤ q`) to a permutation of `Fin q`. -/
theorem exists_perm_extending_inj {m q : ℕ} (hmq : m ≤ q) (f : Fin m → Fin q)
    (hinj : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin q), ∀ i : Fin m, σ ⟨i.val, by omega⟩ = f i := by
  classical
  let dom : Finset (Fin q) := Finset.univ.filter fun x : Fin q => x.val < m
  let img : Finset (Fin q) := Finset.univ.image f
  have hcard_dom : dom.card = m := by
    refine Finset.card_eq_of_bijective (fun i hi => ⟨i, by omega⟩) ?_ ?_ ?_
    · intro x hx; exact ⟨x.val, (Finset.mem_filter.mp hx).2, rfl⟩
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i j _ _ h; exact congrArg Fin.val h
  have hcard_img : img.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard_compl : (Finset.univ \ dom).card = (Finset.univ \ img).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      hcard_dom, hcard_img]
  obtain ⟨eCompl⟩ := Fintype.card_eq.mp (by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hcard_compl :
      Fintype.card ↑(Finset.univ \ dom) = Fintype.card ↑(Finset.univ \ img))
  let fwd : Fin q → Fin q := fun x =>
    if hx : x.val < m then f ⟨x.val, hx⟩
    else (eCompl ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hx (Finset.mem_filter.mp h).2⟩⟩).1
  have hfwd_inj : Function.Injective fwd := by
    intro x₁ x₂ heq
    dsimp only [fwd] at heq
    by_cases h1 : x₁.val < m <;> by_cases h2 : x₂.val < m
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact Fin.ext (by have := congrArg Fin.val (hinj heq); simpa using this)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hmem : f ⟨x₁.val, h1⟩ ∈ img :=
        Finset.mem_image.mpr ⟨⟨x₁.val, h1⟩, Finset.mem_univ _, rfl⟩
      have hnot := (Finset.mem_sdiff.mp (eCompl ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => h2 (Finset.mem_filter.mp h).2⟩⟩).2).2
      exact False.elim (hnot (heq ▸ hmem))
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hmem : f ⟨x₂.val, h2⟩ ∈ img :=
        Finset.mem_image.mpr ⟨⟨x₂.val, h2⟩, Finset.mem_univ _, rfl⟩
      have hnot := (Finset.mem_sdiff.mp (eCompl ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => h1 (Finset.mem_filter.mp h).2⟩⟩).2).2
      exact False.elim (hnot (heq.symm ▸ hmem))
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eCompl.injective (Subtype.ext heq))
  refine ⟨Equiv.ofBijective fwd ((Finite.injective_iff_bijective).mp hfwd_inj), fun i => ?_⟩
  change fwd ⟨i.val, by omega⟩ = f i
  simp [fwd, i.isLt]

/-- Exact correctness of `disjointUCVDCheck`: returns `true` iff there exists `Y ⊆ V(G) \ A` with
`|Y| ≤ kRem` such that `G - Y` is a uniform cluster graph. -/
theorem disjointUCVDCheck_eq_true_iff {G : Graph} {A : List ℕ} {kRem : ℕ}
    (hnd : G.vertices.Nodup) (hAsub : ∀ a ∈ A, a ∈ G.vertices) (hAnd : A.Nodup)
    (hclB : IsClusterGraph
      (inducedSubgraphList G (G.vertices.filter fun v => !A.contains v)).induced) :
    disjointUCVDCheck G A kRem = true ↔
      ∃ Y : Finset {v // v ∈ G.vertices}, (∀ v ∈ Y, v.1 ∉ A) ∧ Y.card ≤ kRem ∧
        IsUniformClusterGraph (G.induced.induce {v | v ∉ Y}) := by
  classical
  let B := G.vertices.filter fun v => !A.contains v
  let GA := inducedSubgraphList G A
  let GB := inducedSubgraphList G B
  let repsA := repsOf GA
  let repsB := repsOf GB
  have hndB : B.Nodup := hnd.filter _
  have hcardV : Fintype.card {v // v ∈ G.vertices} = G.vertices.length := by
    have heq : Fintype.card {v // v ∈ G.vertices} = G.vertices.toFinset.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
          invFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, List.toFinset_card_of_nodup hnd]
  constructor
  · -- Soundness: `disjointUCVDCheck = true → ∃ Y`
    intro hchk
    unfold disjointUCVDCheck at hchk
    split_ifs at hchk with hempty hnotcl
    · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hempty
      obtain ⟨hAe, hle⟩ := hempty
      refine ⟨Finset.univ, (fun _ _ h => by rw [hAe] at h; cases h),
        by rw [Finset.card_univ, hcardV]; exact hle, ?_⟩
      refine ⟨0, ?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans]
        intro u; exact absurd (Finset.mem_univ u.1) u.2
      · intro c; obtain ⟨⟨_, hv⟩, _⟩ := c.exists_rep; exact absurd (Finset.mem_univ _) hv
    · have hclA : IsClusterGraph GA.induced := by
        exact (isClusterBool_eq_true_iff GA).mp (by simpa using hnotcl)
      simp only [List.any_eq_true, List.mem_range] at hchk
      obtain ⟨c0, hc0, p0, hp0, hAt⟩ := hchk
      let c := c0 + 1
      let pTot := p0 + 1
      have hcpos : 0 < c := Nat.succ_pos c0
      dsimp only [disjointUCVDCheckAt] at hAt
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hAt
      obtain ⟨⟨⟨⟨⟨hMulLe, hLenLe⟩, hallLe⟩, hRepsALe⟩, hNeedLe⟩, hDec⟩ := hAt
      let smallA := repsA.filter fun rA => decide ((clOf GA rA).length < c)
      let fullA := repsA.filter fun rA => decide ((clOf GA rA).length = c)
      let pNeed := pTot - fullA.length
      let q := repsB.length
      change ∀ rA ∈ repsA, (clOf GA rA).length ≤ c at hallLe
      change repsA.length ≤ pTot at hRepsALe
      change pNeed ≤ q at hNeedLe
      have hlenW : (disjointUCVDMatrix G A c pTot).length = q * q :=
        flatMap_range_map_length q _
      have hPM := (BipartitePerfectMatching.mem_iff_of_length_eq hlenW).mp
        ((BipartitePerfectMatching.decider_eq_true_iff _).mp hDec)
      obtain ⟨σ, hσ⟩ := hPM
      have hσ_entry : ∀ i : Fin q,
          disjointUCVDEntry G GA GB A smallA repsB c pNeed i.val (σ i).val = true := by
        intro i
        have hi := hσ i
        dsimp only [BipartitePerfectMatching.graph, BipartitePerfectMatching.adj] at hi
        rw [disjointUCVDMatrix, flatMap_range_map_getD q _ i.isLt (σ i).isLt] at hi
        exact hi
      -- Check `smallA.length + fullA.length = repsA.length`
      have hsplitA : smallA.length + fullA.length = repsA.length := by
        have hdisj : Disjoint smallA.toFinset fullA.toFinset := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          have h1 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hr1)).2
          have h2 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hr2)).2
          omega
        have hunion : smallA.toFinset ∪ fullA.toFinset = repsA.toFinset := by
          ext r
          simp only [Finset.mem_union, List.mem_toFinset, smallA, fullA, List.mem_filter,
            decide_eq_true_eq]
          constructor
          · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
          · intro hr
            have hle := hallLe r hr
            by_cases hlt : (clOf GA r).length < c
            · exact Or.inl ⟨hr, hlt⟩
            · exact Or.inr ⟨hr, by omega⟩
        have hcard := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj,
          List.toFinset_card_of_nodup ((repsOf_nodup hAnd).filter _),
          List.toFinset_card_of_nodup ((repsOf_nodup hAnd).filter _),
          List.toFinset_card_of_nodup (repsOf_nodup hAnd)] at hcard
        exact hcard
      have hsmallLeNeed : smallA.length ≤ pNeed := by omega
      -- Build the `pTot` cliques of size `c` as `Finset {v // v ∈ G.vertices}`:
      -- 1) `fullA` cliques: `clOf GA rA` (size `c`)
      -- 2) `i < smallA.length`: `clOf GA smallA[i]` ∪ first `c - |clOf GA smallA[i]|`
      -- type-`smallA[i]` vertices of `clOf GB repsB[σ i]`
      -- 3) `smallA.length ≤ i < pNeed`: first `c` type-`none` vertices of `clOf GB repsB[σ i]`
      let liftSet : List ℕ → Finset {v // v ∈ G.vertices} := fun l =>
        Finset.univ.filter fun v => v.1 ∈ l
      have hcard_lift : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x ∈ G.vertices) →
          (liftSet l).card = l.length := by
        intro l hndL hsubL
        have hinj : ((liftSet l).image Subtype.val).card = (liftSet l).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have heq : (liftSet l).image Subtype.val = l.toFinset := by
          ext x
          simp only [Finset.mem_image, liftSet, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset]
          exact ⟨fun ⟨v, hv, hxv⟩ => hxv ▸ hv, fun hx => ⟨⟨x, hsubL x hx⟩, hx, rfl⟩⟩
        rw [← hinj, heq, List.toFinset_card_of_nodup hndL]
      let partFull : Fin fullA.length → List ℕ := fun i => clOf GA (fullA[i.val]'i.isLt)
      let partNeed : Fin pNeed → List ℕ := fun i =>
        let j : Fin q := σ ⟨i.val, by omega⟩
        let rB := repsB[j.val]'j.isLt
        if hi : i.val < smallA.length then
          let rA := smallA[i.val]'hi
          clOf GA rA ++ ((clOf GB rB).filter (isTypeClique G GA A rA)).take (c -
            (clOf GA rA).length)
        else
          ((clOf GB rB).filter (isTypeNone G A)).take c
      let allParts : Fin (fullA.length + pNeed) → List ℕ := fun idx =>
        if h : idx.val < fullA.length then partFull ⟨idx.val, h⟩
        else partNeed ⟨idx.val - fullA.length, by omega⟩
      -- Helper properties for each `idx : Fin (fullA.length + pNeed)`
      have hpart_props : ∀ idx : Fin (fullA.length + pNeed),
          (allParts idx).Nodup ∧ (allParts idx).length = c ∧
          (∀ x ∈ allParts idx, x ∈ G.vertices) ∧
          (∀ x ∈ allParts idx, ∀ y ∈ allParts idx, x ≠ y → G.toSimpleGraph.Adj x y) := by
        intro idx
        dsimp only [allParts]
        split_ifs with hfull
        · let rA := fullA[idx.val]'hfull
          have hrA_mem : rA ∈ fullA := List.getElem_mem hfull
          have hrA_rep : rA ∈ repsA := (List.mem_filter.mp hrA_mem).1
          have hrA_A : rA ∈ A := ((mem_repsOf_iff rA).mp hrA_rep).1
          have hrA_len : (clOf GA rA).length = c := of_decide_eq_true (List.mem_filter.mp hrA_mem).2
          refine ⟨clOf_nodup hAnd rA, hrA_len,
            fun x hx => hAsub x (clOf_subset_vertices hrA_A x hx),
            fun x hx y hy hxy => (inducedSubgraphList_adj_iff G A
              (clOf_subset_vertices hrA_A x hx) (clOf_subset_vertices hrA_A y hy)).mp
              (clOf_isClique hclA hrA_A hx hy hxy)⟩
        · let i : Fin pNeed := ⟨idx.val - fullA.length, by omega⟩
          let j : Fin q := σ ⟨i.val, by omega⟩
          let rB := repsB[j.val]'j.isLt
          have hrB_rep : rB ∈ repsB := List.getElem_mem j.isLt
          have hrB_B : rB ∈ B := ((mem_repsOf_iff rB).mp hrB_rep).1
          have hEnt := hσ_entry ⟨i.val, by omega⟩
          dsimp only [disjointUCVDEntry] at hEnt
          have hrB_getD : repsB.getD j.val 0 = rB := getD_eq_getElem_of_lt _ _ j.isLt
          dsimp only [partNeed]
          split_ifs with hi
          · let rA := smallA[i.val]'hi
            have hrA_mem : rA ∈ smallA := List.getElem_mem hi
            have hrA_rep : rA ∈ repsA := (List.mem_filter.mp hrA_mem).1
            have hrA_A : rA ∈ A := ((mem_repsOf_iff rA).mp hrA_rep).1
            have hrA_lt : (clOf GA rA).length < c :=
              of_decide_eq_true (List.mem_filter.mp hrA_mem).2
            have hi' : i.val < smallA.length := hi
            have hrB_getD' : repsB.getD (σ ⟨i.val, by omega⟩).val 0 = rB := hrB_getD
            simp only [hi', ↓reduceIte, hrB_getD', getD_eq_getElem_of_lt _ _ hi',
              decide_eq_true_eq] at hEnt
            let tail := ((clOf GB rB).filter (isTypeClique G GA A rA)).take (c -
              (clOf GA rA).length)
            have htail_sub : ∀ x ∈ tail, x ∈ clOf GB rB ∧ isTypeClique G GA A rA x = true :=
              fun x hx => List.mem_filter.mp (List.mem_of_mem_take hx)
            have htail_B : ∀ x ∈ tail, x ∈ B :=
              fun x hx => clOf_subset_vertices hrB_B x (htail_sub x hx).1
            have htail_nd : tail.Nodup := ((clOf_nodup hndB rB).filter _).take
            have htail_len : tail.length = c - (clOf GA rA).length :=
              List.length_take_of_le hEnt
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [List.nodup_append]
              refine ⟨clOf_nodup hAnd rA, htail_nd, fun a ha b hb hab => ?_⟩
              subst hab
              have haA := clOf_subset_vertices hrA_A a ha
              have haB := htail_B a hb
              have := (List.mem_filter.mp haB).2
              simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
              exact this haA
            · dsimp only [rA, i] at htail_len hrA_lt
              rw [List.length_append, htail_len]; omega
            · intro x hx
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact hAsub x (clOf_subset_vertices hrA_A x hx1)
              · exact (List.mem_filter.mp (htail_B x hx2)).1
            · intro x hx y hy hxy
              rcases List.mem_append.mp hx with hx1 | hx2 <;>
                rcases List.mem_append.mp hy with hy1 | hy2
              · exact (inducedSubgraphList_adj_iff G A
                  (clOf_subset_vertices hrA_A x hx1) (clOf_subset_vertices hrA_A y hy1)).mp
                  (clOf_isClique hclA hrA_A hx1 hy1 hxy)
              · exact (((isTypeClique_eq_true_iff G GA A rA y).mp (htail_sub y hy2).2 x
                  (clOf_subset_vertices hrA_A x hx1)).mpr hx1).symm
              · exact ((isTypeClique_eq_true_iff G GA A rA x).mp (htail_sub x hx2).2 y
                  (clOf_subset_vertices hrA_A y hy1)).mpr hy1
              · exact (inducedSubgraphList_adj_iff G B (htail_B x hx2) (htail_B y hy2)).mp
                  (clOf_isClique hclB hrB_B (htail_sub x hx2).1 (htail_sub y hy2).1 hxy)
          · have hi' : ¬ i.val < smallA.length := hi
            have hrB_getD' : repsB.getD (σ ⟨i.val, by omega⟩).val 0 = rB := hrB_getD
            simp only [hi', i.isLt, ↓reduceIte, hrB_getD', decide_eq_true_eq] at hEnt
            let tail := ((clOf GB rB).filter (isTypeNone G A)).take c
            have htail_sub : ∀ x ∈ tail, x ∈ clOf GB rB ∧ isTypeNone G A x = true :=
              fun x hx => List.mem_filter.mp (List.mem_of_mem_take hx)
            have htail_B : ∀ x ∈ tail, x ∈ B :=
              fun x hx => clOf_subset_vertices hrB_B x (htail_sub x hx).1
            refine ⟨((clOf_nodup hndB rB).filter _).take, List.length_take_of_le hEnt,
              fun x hx => (List.mem_filter.mp (htail_B x hx)).1,
              fun x hx y hy hxy =>
                (inducedSubgraphList_adj_iff G B (htail_B x hx) (htail_B y hy)).mp
                (clOf_isClique hclB hrB_B (htail_sub x hx).1 (htail_sub y hy).1 hxy)⟩
      -- Pairwise disjointness and no cross edges between distinct `allParts`
      have hpart_sep : ∀ idx₁ idx₂ : Fin (fullA.length + pNeed), idx₁ ≠ idx₂ →
          (∀ x ∈ allParts idx₁, x ∉ allParts idx₂) ∧
          (∀ x ∈ allParts idx₁, ∀ y ∈ allParts idx₂, ¬ G.toSimpleGraph.Adj x y) := by
        -- Characterize membership in `allParts idx` by A-component and B-component!
        have hA_of : ∀ idx : Fin (fullA.length + pNeed), ∀ x ∈ allParts idx, x ∈ A →
            ∃ rA ∈ repsA, x ∈ clOf GA rA ∧
              (if h : idx.val < fullA.length then rA = fullA[idx.val]'h
               else ∃ hi : idx.val - fullA.length < smallA.length,
                 rA = smallA[idx.val - fullA.length]'hi) := by
          intro idx x hx hxA
          dsimp only [allParts] at hx
          split_ifs at hx with hfull
          · refine ⟨fullA[idx.val]'hfull, (List.mem_filter.mp (List.getElem_mem hfull)).1, hx, ?_⟩
            simp only [hfull, ↓reduceDIte]
          · dsimp only [partNeed] at hx
            split_ifs at hx with hi
            · rcases List.mem_append.mp hx with hx1 | hx2
              · refine ⟨smallA[idx.val - fullA.length]'hi,
                  (List.mem_filter.mp (List.getElem_mem hi)).1, hx1, ?_⟩
                simp only [hfull, ↓reduceDIte]
                exact ⟨(by simpa using hi : idx.val - fullA.length < smallA.length), trivial⟩
              · have hxB := clOf_subset_vertices ((mem_repsOf_iff _).mp (List.getElem_mem _)).1
                  x (List.mem_filter.mp (List.mem_of_mem_take hx2)).1
                have := (List.mem_filter.mp hxB).2
                simp [hxA] at this
            · have hxB := clOf_subset_vertices ((mem_repsOf_iff _).mp (List.getElem_mem _)).1
                x (List.mem_filter.mp (List.mem_of_mem_take hx)).1
              have := (List.mem_filter.mp hxB).2
              simp [hxA] at this
        have hB_of : ∀ idx : Fin (fullA.length + pNeed), ∀ x ∈ allParts idx, x ∉ A →
            ∃ (hnot : ¬ idx.val < fullA.length),
              let i : Fin pNeed := ⟨idx.val - fullA.length, by omega⟩
              let j : Fin q := σ ⟨i.val, by omega⟩
              x ∈ clOf GB (repsB[j.val]'j.isLt) ∧
              (if hi : i.val < smallA.length then
                isTypeClique G GA A (smallA[i.val]'hi) x = true
               else isTypeNone G A x = true) := by
          intro idx x hx hxA
          dsimp only [allParts] at hx
          split_ifs at hx with hfull
          · exact absurd (clOf_subset_vertices
              ((mem_repsOf_iff _).mp (List.mem_filter.mp (List.getElem_mem hfull)).1).1 x hx) hxA
          · refine ⟨hfull, ?_⟩
            dsimp only [partNeed] at hx
            split_ifs at hx with hi
            · rcases List.mem_append.mp hx with hx1 | hx2
              · exact absurd (clOf_subset_vertices
                  ((mem_repsOf_iff _).mp (List.mem_filter.mp (List.getElem_mem hi)).1).1 x hx1) hxA
              · have hm := List.mem_filter.mp (List.mem_of_mem_take hx2)
                exact ⟨hm.1, by simp only [hi, ↓reduceDIte]; exact hm.2⟩
            · have hm := List.mem_filter.mp (List.mem_of_mem_take hx)
              exact ⟨hm.1, by simp only [hi, ↓reduceDIte]; exact hm.2⟩
        -- Helper: distinct indices in `fullA ∪ smallA` give distinct `rA`
        have hrA_ne : ∀ idx₁ idx₂ : Fin (fullA.length + pNeed), idx₁ ≠ idx₂ →
            ∀ r₁ r₂,
            (if h : idx₁.val < fullA.length then r₁ = fullA[idx₁.val]'h
             else ∃ hi : idx₁.val - fullA.length < smallA.length,
               r₁ = smallA[idx₁.val - fullA.length]'hi) →
            (if h : idx₂.val < fullA.length then r₂ = fullA[idx₂.val]'h
             else ∃ hi : idx₂.val - fullA.length < smallA.length,
               r₂ = smallA[idx₂.val - fullA.length]'hi) →
            r₁ ≠ r₂ := by
          intro idx₁ idx₂ hne r₁ r₂ h₁ h₂ heq
          subst heq
          split_ifs at h₁ with hf₁ <;> split_ifs at h₂ with hf₂
          · subst h₁
            have := (List.Nodup.getElem_inj_iff ((repsOf_nodup hAnd).filter _)).mp h₂
            exact hne (Fin.ext this)
          · obtain ⟨hi₂, hr₂⟩ := h₂
            have h1 := of_decide_eq_true
              (List.mem_filter.mp (show r₁ ∈ fullA from h₁.symm ▸ List.getElem_mem hf₁)).2
            have h2 := of_decide_eq_true
              (List.mem_filter.mp (show r₁ ∈ smallA from hr₂.symm ▸ List.getElem_mem hi₂)).2
            omega
          · obtain ⟨hi₁, hr₁⟩ := h₁
            have h1 := of_decide_eq_true
              (List.mem_filter.mp (show r₁ ∈ smallA from hr₁.symm ▸ List.getElem_mem hi₁)).2
            have h2 := of_decide_eq_true
              (List.mem_filter.mp (show r₁ ∈ fullA from h₂.symm ▸ List.getElem_mem hf₂)).2
            omega
          · obtain ⟨hi₁, hr₁⟩ := h₁
            obtain ⟨hi₂, hr₂⟩ := h₂
            have h3 := (List.Nodup.getElem_inj_iff ((repsOf_nodup hAnd).filter _)).mp
              (hr₁.symm.trans hr₂)
            exact hne (Fin.ext (by omega))
        intro idx₁ idx₂ hne
        constructor
        · intro x hx₁ hx₂
          by_cases hxA : x ∈ A
          · obtain ⟨r₁, hr₁, hcl₁, hspec₁⟩ := hA_of idx₁ x hx₁ hxA
            obtain ⟨r₂, hr₂, hcl₂, hspec₂⟩ := hA_of idx₂ x hx₂ hxA
            exact clOf_disjoint_of_ne_reps hclA hr₁ hr₂ (hrA_ne idx₁ idx₂ hne r₁ r₂ hspec₁ hspec₂)
              x hcl₁ hcl₂
          · obtain ⟨hn₁, hcl₁, _⟩ := hB_of idx₁ x hx₁ hxA
            obtain ⟨hn₂, hcl₂, _⟩ := hB_of idx₂ x hx₂ hxA
            have hi_ne : (⟨idx₁.val - fullA.length, by omega⟩ : Fin q) ≠
                ⟨idx₂.val - fullA.length, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this
              exact hne (Fin.ext (by omega))
            let j₁ := σ ⟨idx₁.val - fullA.length, by omega⟩
            let j₂ := σ ⟨idx₂.val - fullA.length, by omega⟩
            have hσ_ne : j₁ ≠ j₂ := σ.injective.ne hi_ne
            have hrB_ne : repsB[j₁.val]'j₁.isLt ≠ repsB[j₂.val]'j₂.isLt := fun h =>
              hσ_ne (Fin.ext ((List.Nodup.getElem_inj_iff (repsOf_nodup hndB)).mp h))
            exact clOf_disjoint_of_ne_reps hclB (List.getElem_mem _) (List.getElem_mem _) hrB_ne
              x hcl₁ hcl₂
        · intro x hx₁ y hy₂ hxy
          by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
          · obtain ⟨r₁, hr₁, hcl₁, hspec₁⟩ := hA_of idx₁ x hx₁ hxA
            obtain ⟨r₂, hr₂, hcl₂, hspec₂⟩ := hA_of idx₂ y hy₂ hyA
            exact not_adj_of_ne_reps hclA hr₁ hr₂ (hrA_ne idx₁ idx₂ hne r₁ r₂ hspec₁ hspec₂)
              hcl₁ hcl₂ ((inducedSubgraphList_adj_iff G A hxA hyA).mpr hxy)
          · obtain ⟨r₁, hr₁, hcl₁, hspec₁⟩ := hA_of idx₁ x hx₁ hxA
            obtain ⟨hn₂, _, htype₂⟩ := hB_of idx₂ y hy₂ hyA
            split_ifs at htype₂ with hi₂
            · have hx_in := ((isTypeClique_eq_true_iff G GA A _ y).mp htype₂ x hxA).mp hxy.symm
              have hr₂ : smallA[idx₂.val - fullA.length]'hi₂ ∈ repsA :=
                (List.mem_filter.mp (List.getElem_mem hi₂)).1
              have hi₂' : idx₂.val - fullA.length < smallA.length := hi₂
              have hr_ne := hrA_ne idx₁ idx₂ hne r₁ (smallA[idx₂.val - fullA.length]'hi₂') hspec₁
                (by simp only [hn₂, ↓reduceDIte]; exact ⟨hi₂', trivial⟩)
              exact clOf_disjoint_of_ne_reps hclA hr₁ hr₂ hr_ne x hcl₁ hx_in
            · exact (isTypeNone_eq_true_iff G A y).mp htype₂ x hxA hxy.symm
          · obtain ⟨hn₁, _, htype₁⟩ := hB_of idx₁ x hx₁ hxA
            obtain ⟨r₂, hr₂, hcl₂, hspec₂⟩ := hA_of idx₂ y hy₂ hyA
            split_ifs at htype₁ with hi₁
            · have hy_in := ((isTypeClique_eq_true_iff G GA A _ x).mp htype₁ y hyA).mp hxy
              have hr₁ : smallA[idx₁.val - fullA.length]'hi₁ ∈ repsA :=
                (List.mem_filter.mp (List.getElem_mem hi₁)).1
              have hi₁' : idx₁.val - fullA.length < smallA.length := hi₁
              have hr_ne := hrA_ne idx₁ idx₂ hne (smallA[idx₁.val - fullA.length]'hi₁') r₂
                (by simp only [hn₁, ↓reduceDIte]; exact ⟨hi₁', trivial⟩) hspec₂
              exact clOf_disjoint_of_ne_reps hclA hr₁ hr₂ hr_ne y hy_in hcl₂
            · exact (isTypeNone_eq_true_iff G A x).mp htype₁ y hyA hxy
          · obtain ⟨hn₁, hcl₁, _⟩ := hB_of idx₁ x hx₁ hxA
            obtain ⟨hn₂, hcl₂, _⟩ := hB_of idx₂ y hy₂ hyA
            have hi_ne : (⟨idx₁.val - fullA.length, by omega⟩ : Fin q) ≠
                ⟨idx₂.val - fullA.length, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this
              exact hne (Fin.ext (by omega))
            let j₁ := σ ⟨idx₁.val - fullA.length, by omega⟩
            let j₂ := σ ⟨idx₂.val - fullA.length, by omega⟩
            have hσ_ne : j₁ ≠ j₂ := σ.injective.ne hi_ne
            have hrB_ne : repsB[j₁.val]'j₁.isLt ≠ repsB[j₂.val]'j₂.isLt := fun h =>
              hσ_ne (Fin.ext ((List.Nodup.getElem_inj_iff (repsOf_nodup hndB)).mp h))
            have hxB : x ∈ B := List.mem_filter.mpr ⟨(hpart_props idx₁).2.2.1 x hx₁, by simp [hxA]⟩
            have hyB : y ∈ B := List.mem_filter.mpr ⟨(hpart_props idx₂).2.2.1 y hy₂, by simp [hyA]⟩
            exact not_adj_of_ne_reps hclB (List.getElem_mem _) (List.getElem_mem _) hrB_ne
              hcl₁ hcl₂ ((inducedSubgraphList_adj_iff G B hxB hyB).mpr hxy)
      -- Assemble `U = ⋃ idx, liftSet (allParts idx)` and `Y = univ \ U`
      let U : Finset {v // v ∈ G.vertices} :=
        Finset.univ.biUnion fun idx : Fin (fullA.length + pNeed) => liftSet (allParts idx)
      let Y : Finset {v // v ∈ G.vertices} := Finset.univ \ U
      have hdisjU :
          ((Finset.univ : Finset (Fin (fullA.length + pNeed))) :
            Set (Fin (fullA.length + pNeed))).PairwiseDisjoint
          (fun idx => liftSet (allParts idx)) := by
        intro idx₁ _ idx₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        exact (hpart_sep idx₁ idx₂ hne).1 v.1 (Finset.mem_filter.mp hv₁).2
          (Finset.mem_filter.mp hv₂).2
      have hU_card : U.card = pTot * c := by
        rw [Finset.card_biUnion hdisjU]
        have hsum : (∑ idx : Fin (fullA.length + pNeed), (liftSet (allParts idx)).card) =
            ∑ _idx : Fin (fullA.length + pNeed), c := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hp := hpart_props idx
          rw [hcard_lift _ hp.1 hp.2.2.1, hp.2.1]
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hfp : fullA.length + pNeed = pTot := by
          have : fullA.length ≤ repsA.length := List.length_filter_le _ _
          omega
        rw [hfp]
      have hA_in_U : ∀ a (ha : a ∈ A), (⟨a, hAsub a ha⟩ : {v // v ∈ G.vertices}) ∈ U := by
        intro a ha
        obtain ⟨rA, ⟨hrA_rep, ha_cl⟩, _⟩ := exists_unique_rep hclA ha
        have hle := hallLe rA hrA_rep
        by_cases hlt : (clOf GA rA).length < c
        · have hrA_sm : rA ∈ smallA := List.mem_filter.mpr ⟨hrA_rep, decide_eq_true hlt⟩
          obtain ⟨i, hi, hrA_eq⟩ := List.mem_iff_getElem.mp hrA_sm
          let idx : Fin (fullA.length + pNeed) := ⟨fullA.length + i, by omega⟩
          refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          dsimp only [allParts, idx]
          have hni : ¬ (fullA.length + i) < fullA.length := by omega
          simp only [hni, ↓reduceDIte]
          dsimp only [partNeed]
          have hi' : fullA.length + i - fullA.length < smallA.length := by omega
          simp only [hi', ↓reduceDIte]
          refine List.mem_append_left _ ?_
          have : smallA[fullA.length + i - fullA.length]'hi' = rA := by
            convert hrA_eq using 2; omega
          rwa [this]
        · have hrA_fl : rA ∈ fullA := List.mem_filter.mpr ⟨hrA_rep, decide_eq_true (by omega)⟩
          obtain ⟨i, hi, hrA_eq⟩ := List.mem_iff_getElem.mp hrA_fl
          let idx : Fin (fullA.length + pNeed) := ⟨i, by omega⟩
          refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          dsimp only [allParts, partFull, idx]
          simp only [hi, ↓reduceDIte, hrA_eq]
          exact ha_cl
      refine ⟨Y, ?_, ?_, ?_⟩
      · intro v hvY hvA
        have hvnotU := (Finset.mem_sdiff.mp hvY).2
        exact hvnotU (hA_in_U v.1 hvA)
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcardV, hU_card]
        change pTot * c ≤ G.vertices.length at hMulLe
        change G.vertices.length ≤ pTot * c + kRem at hLenLe
        omega
      · refine ⟨c, (isUniformClusterGraphOfSize_iff_exists_partition hcpos).mpr ?_⟩
        let liftSub : Fin (fullA.length + pNeed) → Finset {v : {u // u ∈ G.vertices} // v ∉ Y} :=
          fun idx => Finset.univ.filter fun w => w.1.1 ∈ allParts idx
        have hY_iff : ∀ v : {u // u ∈ G.vertices}, v ∉ Y ↔ v ∈ U := fun v => by
          simp [Y]
        refine ⟨Finset.univ.image liftSub, ?_, ?_, ?_, ?_⟩
        · intro C hC
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hC
          have hp := hpart_props idx
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            have hne' : x.1.1 ≠ y.1.1 := fun h => hxy (Subtype.ext (Subtype.ext h))
            exact hp.2.2.2 x.1.1 hx' y.1.1 hy' hne'
          · have heq : (liftSub idx).card = (liftSet (allParts idx)).card := by
              refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
              · intro w hw
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
              · intro w₁ _ w₂ _ h; exact Subtype.ext h
              · intro v hv
                have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hv⟩
                exact ⟨⟨v, (hY_iff v).mpr hvU⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
            rw [heq, hcard_lift _ hp.1 hp.2.2.1, hp.2.1]
        · intro C₁ hC₁ C₂ hC₂ hne
          obtain ⟨idx₁, _, rfl⟩ := Finset.mem_image.mp hC₁
          obtain ⟨idx₂, _, rfl⟩ := Finset.mem_image.mp hC₂
          have hidx_ne : idx₁ ≠ idx₂ := fun h => hne (congrArg liftSub h)
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          exact (hpart_sep idx₁ idx₂ hidx_ne).1 w.1.1 (Finset.mem_filter.mp hw₁).2
            (Finset.mem_filter.mp hw₂).2
        · intro w
          have hwU : w.1 ∈ U := (hY_iff w.1).mp w.2
          obtain ⟨idx, _, hwidx⟩ := Finset.mem_biUnion.mp hwU
          exact ⟨liftSub idx, Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwidx).2⟩⟩
        · intro u v huv
          have huU : u.1 ∈ U := (hY_iff u.1).mp u.2
          have hvU : v.1 ∈ U := (hY_iff v.1).mp v.2
          obtain ⟨idx₁, _, hu₁⟩ := Finset.mem_biUnion.mp huU
          obtain ⟨idx₂, _, hv₂⟩ := Finset.mem_biUnion.mp hvU
          have hidx_eq : idx₁ = idx₂ := by
            by_contra hne
            exact (hpart_sep idx₁ idx₂ hne).2 u.1.1 (Finset.mem_filter.mp hu₁).2
              v.1.1 (Finset.mem_filter.mp hv₂).2 huv
          subst hidx_eq
          exact ⟨liftSub idx₁, Finset.mem_image.mpr ⟨idx₁, Finset.mem_univ _, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv₂).2⟩⟩
  · -- Completeness: `∃ Y → disjointUCVDCheck = true`
    rintro ⟨Y, hYA, hYle, ⟨c, hUc⟩⟩
    unfold disjointUCVDCheck
    split_ifs with hempty hnotcl
    · rfl
    · exfalso
      have hnotcl' : ¬ IsClusterGraph GA.induced := by
        rw [← isClusterBool_eq_true_iff GA]
        intro ht; rw [ht] at hnotcl; simp at hnotcl
      apply hnotcl'
      rw [isClusterGraph_iff_adj_trans]
      intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
      have huG := hAsub u hu
      have hvG := hAsub v hv
      have hwG := hAsub w hw
      have huY : (⟨u, huG⟩ : {x // x ∈ G.vertices}) ∉ Y := fun h => hYA _ h hu
      have hvY : (⟨v, hvG⟩ : {x // x ∈ G.vertices}) ∉ Y := fun h => hYA _ h hv
      have hwY : (⟨w, hwG⟩ : {x // x ∈ G.vertices}) ∉ Y := fun h => hYA _ h hw
      have huvG := (inducedSubgraphList_adj_iff G A hu hv).mp huv
      have hvwG := (inducedSubgraphList_adj_iff G A hv hw).mp hvw
      have huwG := isClusterGraph_iff_adj_trans.mp hUc.1 ⟨⟨u, huG⟩, huY⟩ ⟨⟨v, hvG⟩, hvY⟩
        ⟨⟨w, hwG⟩, hwY⟩ (fun h => huw (Subtype.ext (congrArg (fun x => x.1.1) h))) huvG hvwG
      exact (inducedSubgraphList_adj_iff G A hu hw).mpr huwG
    · have hclA : IsClusterGraph GA.induced :=
        (isClusterBool_eq_true_iff GA).mp (by simpa using hnotcl)
      let U : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v ∉ Y
      have hU_card_add : Y.card + U.card = G.vertices.length := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset {v // v ∈ G.vertices})) (p := fun v => v ∈ Y)
        have hYeq : (Finset.univ.filter fun v : {v // v ∈ G.vertices} => v ∈ Y) = Y := by
          ext v; simp
        rw [hYeq] at h1
        change Y.card + U.card = Fintype.card {v // v ∈ G.vertices} at h1
        omega
      have hU_nonempty : U.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hAempty : A = [] := by
          cases hA : A with
          | nil => rfl
          | cons a tl =>
            have haA : a ∈ A := hA ▸ List.mem_cons_self
            have haU : (⟨a, hAsub a haA⟩ : {v // v ∈ G.vertices}) ∈ U :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hYA _ h haA⟩
            rw [hne] at haU; exact absurd haU (Finset.notMem_empty _)
        have hVle : G.vertices.length ≤ kRem := by
          rw [hne, Finset.card_empty] at hU_card_add; omega
        simp [hAempty, hVle] at hempty
      -- Since `U` is nonempty, `c ≥ 1` and there is a partition `P` of `{v // v ∉ Y}` into `pTot`
      -- cliques of size `c`
      obtain ⟨v₀, hv₀U⟩ := hU_nonempty
      have hv₀Y : v₀ ∉ Y := (Finset.mem_filter.mp hv₀U).2
      have hcpos : 0 < c := by
        have hsz := hUc.2 ((G.induced.induce {v | v ∉ Y}).connectedComponentMk ⟨v₀, hv₀Y⟩)
        rw [← @Nat.card_eq_fintype_card] at hsz
        have hpos : 0 < Nat.card ((G.induced.induce {v | v ∉ Y}).connectedComponentMk ⟨v₀,
          hv₀Y⟩).supp := by
          rw [Nat.card_pos_iff]
          exact ⟨⟨⟨⟨v₀, hv₀Y⟩, rfl⟩⟩, Set.toFinite _⟩
        omega
      obtain ⟨P, hPcl, hPdisj, hPcov, hPedge⟩ :=
        (isUniformClusterGraphOfSize_iff_exists_partition hcpos).mp hUc
      let pTot := P.card
      have hU_eq_mul : U.card = pTot * c := by
        have hsubCard : Fintype.card ↑{v : {u // u ∈ G.vertices} | v ∉ Y} = U.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
              invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hunion : P.biUnion id = Finset.univ := by
          ext w
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          exact hPcov w
        have hcard := congrArg Finset.card hunion
        rw [Finset.card_biUnion (by intro C₁ hC₁ C₂ hC₂ hne; exact hPdisj C₁ hC₁ C₂ hC₂ hne),
          Finset.card_univ, hsubCard] at hcard
        have hsum : ∑ C ∈ P, C.card = pTot * c := by
          rw [Finset.sum_congr rfl (fun C hC => (hPcl C hC).2), Finset.sum_const, smul_eq_mul]
        dsimp only [id] at hcard
        omega
      have hpTotPos : 0 < pTot := by
        by_contra h0
        have hp0 : pTot = 0 := by omega
        rw [hp0, zero_mul] at hU_eq_mul
        exact Finset.card_ne_zero_of_mem hv₀U hU_eq_mul
      have hcLe : c ≤ G.vertices.length := by nlinarith
      have hpLe : pTot ≤ G.vertices.length := by nlinarith
      simp only [List.any_eq_true, List.mem_range]
      refine ⟨c - 1, by omega, pTot - 1, by omega, ?_⟩
      have hcEq : c - 1 + 1 = c := by omega
      have hpEq : pTot - 1 + 1 = pTot := by omega
      rw [hcEq, hpEq]
      dsimp only [disjointUCVDCheckAt]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      -- Each `rA ∈ repsA` maps into a unique `compOf rA ∈ P` containing `clOf GA rA`
      have hcomp_of_rA : ∀ (rA : ℕ) (hrA : rA ∈ repsA), ∃ C ∈ P, ∀ (a : ℕ) (ha : a ∈ clOf GA rA),
          ∃ haY : (⟨a, hAsub a (clOf_subset_vertices ((mem_repsOf_iff rA).mp hrA).1 a ha)⟩ :
            {v // v ∈ G.vertices}) ∉ Y,
          (⟨⟨a, hAsub a (clOf_subset_vertices ((mem_repsOf_iff rA).mp hrA).1 a ha)⟩, haY⟩ :
            {v : {u // u ∈ G.vertices} // v ∉ Y}) ∈ C := by
        intro rA hrA
        have hrAA : rA ∈ A := ((mem_repsOf_iff rA).mp hrA).1
        have hrAY : (⟨rA, hAsub rA hrAA⟩ : {v // v ∈ G.vertices}) ∉ Y := fun h => hYA _ h hrAA
        obtain ⟨C, hCP, hrAC⟩ := hPcov ⟨⟨rA, hAsub rA hrAA⟩, hrAY⟩
        refine ⟨C, hCP, fun a ha => ?_⟩
        have haA : a ∈ A := clOf_subset_vertices hrAA a ha
        have haY : (⟨a, hAsub a haA⟩ : {v // v ∈ G.vertices}) ∉ Y := fun h => hYA _ h haA
        refine ⟨haY, ?_⟩
        by_cases har : a = rA
        · subst har; exact hrAC
        · have hadj : G.toSimpleGraph.Adj rA a :=
            (inducedSubgraphList_adj_iff G A hrAA haA).mp
              (clOf_isClique hclA hrAA (mem_clOf_self GA rA) ha (Ne.symm har))
          obtain ⟨C', hC'P, hrAC', haC'⟩ := hPedge ⟨⟨rA, hAsub rA hrAA⟩, hrAY⟩
            ⟨⟨a, hAsub a haA⟩, haY⟩ hadj
          have hCeq : C' = C := by
            by_contra hne
            exact Finset.disjoint_left.mp (hPdisj C' hC'P C hCP hne) hrAC' hrAC
          rwa [← hCeq]
      -- Define `compOf : repsA → P` and prove it is injective and `|clOf GA rA| ≤ c`!
      let compOf : {rA // rA ∈ repsA} → Finset {v : {u // u ∈ G.vertices} // v ∉ Y} :=
        fun r => (hcomp_of_rA r.1 r.2).choose
      have hcompOf_mem : ∀ r : {rA // rA ∈ repsA}, compOf r ∈ P :=
        fun r => (hcomp_of_rA r.1 r.2).choose_spec.1
      have hcompOf_sub : ∀ (r : {rA // rA ∈ repsA}) (a : ℕ) (ha : a ∈ clOf GA r.1),
          ∃ haY : (⟨a, hAsub a (clOf_subset_vertices ((mem_repsOf_iff r.1).mp r.2).1 a ha)⟩ :
            {v // v ∈ G.vertices}) ∉ Y,
          (⟨⟨a, hAsub a (clOf_subset_vertices ((mem_repsOf_iff r.1).mp r.2).1 a ha)⟩, haY⟩ :
            {v : {u // u ∈ G.vertices} // v ∉ Y}) ∈ compOf r :=
        fun r => (hcomp_of_rA r.1 r.2).choose_spec.2
      have hcompOf_inj : Function.Injective compOf := by
        intro r₁ r₂ heq
        by_contra hne
        have hrne : r₁.1 ≠ r₂.1 := fun h => hne (Subtype.ext h)
        have hr₁A := ((mem_repsOf_iff r₁.1).mp r₁.2).1
        have hr₂A := ((mem_repsOf_iff r₂.1).mp r₂.2).1
        obtain ⟨h1Y, h1C⟩ := hcompOf_sub r₁ r₁.1 (mem_clOf_self GA r₁.1)
        obtain ⟨h2Y, h2C⟩ := hcompOf_sub r₂ r₂.1 (mem_clOf_self GA r₂.1)
        rw [← heq] at h2C
        have hadjG : G.toSimpleGraph.Adj r₁.1 r₂.1 :=
          (hPcl (compOf r₁) (hcompOf_mem r₁)).1 h1C h2C
            (fun h => hrne (congrArg (fun x => x.1.1) h))
        exact not_adj_of_ne_reps hclA r₁.2 r₂.2 hrne (mem_clOf_self GA r₁.1)
          (mem_clOf_self GA r₂.1) ((inducedSubgraphList_adj_iff G A hr₁A hr₂A).mpr hadjG)
      have hallLe : ∀ rA ∈ repsA, (clOf GA rA).length ≤ c := by
        intro rA hrA
        have hrAA := ((mem_repsOf_iff rA).mp hrA).1
        let r : {x // x ∈ repsA} := ⟨rA, hrA⟩
        have hsub : (clOf GA rA).toFinset ⊆ (compOf r).image (fun w => w.1.1) := by
          intro a ha
          obtain ⟨haY, haC⟩ := hcompOf_sub r a (List.mem_toFinset.mp ha)
          exact Finset.mem_image.mpr ⟨_, haC, rfl⟩
        have h1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup (clOf_nodup hAnd rA)] at h1
        exact le_trans h1 ((Finset.card_image_le).trans (le_of_eq (hPcl _ (hcompOf_mem r)).2))
      have hRepsALe : repsA.length ≤ pTot := by
        have hinj : (Finset.univ.image compOf).card = Fintype.card {rA // rA ∈ repsA} := by
          rw [Finset.card_image_of_injective _ hcompOf_inj, Finset.card_univ]
        have hsub : Finset.univ.image compOf ⊆ P := by
          intro C hC; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hC; exact hcompOf_mem r
        have hcardR : Fintype.card {rA // rA ∈ repsA} = repsA.length := by
          have heq : Fintype.card {rA // rA ∈ repsA} = repsA.toFinset.card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
                invFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [heq, List.toFinset_card_of_nodup (repsOf_nodup hAnd)]
        rw [← hcardR, ← hinj]
        exact Finset.card_le_card hsub
      let smallA := repsA.filter fun rA => decide ((clOf GA rA).length < c)
      let fullA := repsA.filter fun rA => decide ((clOf GA rA).length = c)
      let pNeed := pTot - fullA.length
      let q := repsB.length
      have hsplitA : smallA.length + fullA.length = repsA.length := by
        have hdisj : Disjoint smallA.toFinset fullA.toFinset := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          have h1 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hr1)).2
          have h2 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hr2)).2
          omega
        have hunion : smallA.toFinset ∪ fullA.toFinset = repsA.toFinset := by
          ext r
          simp only [Finset.mem_union, List.mem_toFinset, smallA, fullA, List.mem_filter,
            decide_eq_true_eq]
          constructor
          · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
          · intro hr
            have hle := hallLe r hr
            by_cases hlt : (clOf GA r).length < c
            · exact Or.inl ⟨hr, hlt⟩
            · exact Or.inr ⟨hr, by omega⟩
        have hcard := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj,
          List.toFinset_card_of_nodup ((repsOf_nodup hAnd).filter _),
          List.toFinset_card_of_nodup ((repsOf_nodup hAnd).filter _),
          List.toFinset_card_of_nodup (repsOf_nodup hAnd)] at hcard
        exact hcard
      -- Now match each of the `pNeed = smallA.length + (pTot - repsA.length)` cliques to a distinct
      -- `b : Fin q`!
      let P_A : Finset (Finset {v : {u // u ∈ G.vertices} // v ∉ Y}) := Finset.univ.image compOf
      let P_new : Finset (Finset {v : {u // u ∈ G.vertices} // v ∉ Y}) := P \ P_A
      have hcard_PA : P_A.card = repsA.length := by
        rw [Finset.card_image_of_injective _ hcompOf_inj, Finset.card_univ]
        have heq : Fintype.card {rA // rA ∈ repsA} = repsA.toFinset.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
              invFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, List.toFinset_card_of_nodup (repsOf_nodup hAnd)]
      have hPA_sub : P_A ⊆ P := by
        intro C hC; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hC; exact hcompOf_mem r
      have hcard_Pnew : P_new.card = pTot - repsA.length := by
        rw [Finset.card_sdiff_of_subset hPA_sub, hcard_PA]
      obtain ⟨eNew⟩ := Fintype.card_eq.mp (by simpa [Fintype.card_coe] using hcard_Pnew.symm :
        Fintype.card (Fin (pTot - repsA.length)) = Fintype.card P_new)
      -- Helper: for any `C ∈ P` and any `w ∈ C` with `w.1.1 ∉ A`, `w.1.1` has a unique `b : Fin q`
      -- and ALL vertices of `C` outside `A` lie in `clOf GB repsB[b]`!
      have hC_B_unique : ∀ C ∈ P, ∀ w ∈ C, w.1.1 ∉ A →
          ∃ b : Fin q, w.1.1 ∈ clOf GB (repsB[b.val]'b.isLt) ∧
            ∀ w' ∈ C, w'.1.1 ∉ A → w'.1.1 ∈ clOf GB (repsB[b.val]'b.isLt) := by
        intro C hCP w hw hwA
        have hwB : w.1.1 ∈ B := List.mem_filter.mpr ⟨w.1.2, by simp [hwA]⟩
        obtain ⟨rB, ⟨hrB_rep, hwcl⟩, _⟩ := exists_unique_rep hclB hwB
        obtain ⟨bIdx, hbLt, rfl⟩ := List.mem_iff_getElem.mp hrB_rep
        refine ⟨⟨bIdx, hbLt⟩, hwcl, fun w' hw' hw'A => ?_⟩
        by_cases hww' : w'.1.1 = w.1.1
        · exact hww' ▸ hwcl
        · have hw'B : w'.1.1 ∈ B := List.mem_filter.mpr ⟨w'.1.2, by simp [hw'A]⟩
          have hadjG : G.toSimpleGraph.Adj w.1.1 w'.1.1 :=
            (hPcl C hCP).1 hw hw' (fun h => hww' (congrArg (fun x => x.1.1) h).symm)
          have hadjGB := (inducedSubgraphList_adj_iff G B hwB hw'B).mpr hadjG
          exact mem_clOf_trans hclB ((mem_repsOf_iff _).mp hrB_rep).1 hwcl
            ((mem_clOf_iff GB w.1.1 w'.1.1).mpr (Or.inr ⟨hw'B, hadjGB⟩))
      have hclU : IsClusterGraph (G.induced.induce {v | v ∈ U}) := by
        refine isClusterGraph_iff_adj_trans.mpr fun u v w huw huv hvw => ?_
        exact isClusterGraph_iff_adj_trans.mp hUc.1
          ⟨u.1, (Finset.mem_filter.mp (show u.1 ∈ U from u.2)).2⟩
          ⟨v.1, (Finset.mem_filter.mp (show v.1 ∈ U from v.2)).2⟩
          ⟨w.1, (Finset.mem_filter.mp (show w.1 ∈ U from w.2)).2⟩
          (fun h => huw (Subtype.ext (by have := congrArg Subtype.val h; exact this))) huv hvw
      have hAU : ∀ a (ha : a ∈ A), (⟨a, hAsub a ha⟩ : {v // v ∈ G.vertices}) ∈ U := fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hYA _ h ha⟩
      -- For each `i : Fin pNeed`, define the target clique `C_i ∈ P`, find a witness `w_i ∈ C_i`
      -- with `w_i ∉ A`,
      -- get `b_i : Fin q`, and prove `entry i b_i = true`!
      have hmatch_exist : ∀ i : Fin pNeed,
          ∃ b : Fin q,
            (∃ w ∈ (if hi : i.val < smallA.length then
                compOf ⟨smallA[i.val]'hi, (List.mem_filter.mp (List.getElem_mem hi)).1⟩
              else (eNew ⟨i.val - smallA.length, by omega⟩).1),
              w.1.1 ∉ A ∧ w.1.1 ∈ clOf GB (repsB[b.val]'b.isLt)) ∧
            disjointUCVDEntry G GA GB A smallA repsB c pNeed i.val b.val = true := by
        intro i
        by_cases hi : i.val < smallA.length
        · let rA := smallA[i.val]'hi
          have hrA_mem : rA ∈ smallA := List.getElem_mem hi
          have hrA_rep : rA ∈ repsA := (List.mem_filter.mp hrA_mem).1
          have hrAA : rA ∈ A := ((mem_repsOf_iff rA).mp hrA_rep).1
          have hrA_lt : (clOf GA rA).length < c := of_decide_eq_true (List.mem_filter.mp hrA_mem).2
          let C := compOf ⟨rA, hrA_rep⟩
          have hCP : C ∈ P := hcompOf_mem ⟨rA, hrA_rep⟩
          -- All `w ∈ C` with `w.1.1 ∈ A` lie in `clOf GA rA`
          have hC_A_sub : ∀ w ∈ C, w.1.1 ∈ A → w.1.1 ∈ clOf GA rA := by
            intro w hw hwA
            obtain ⟨r', ⟨hr'_rep, hw_cl'⟩, _⟩ := exists_unique_rep hclA hwA
            obtain ⟨_, hwC'⟩ := hcompOf_sub ⟨r', hr'_rep⟩ w.1.1 hw_cl'
            have hCeq : compOf ⟨r', hr'_rep⟩ = C := by
              by_contra hne
              exact Finset.disjoint_left.mp (hPdisj _ (hcompOf_mem _) _ hCP hne) hwC' hw
            have hreq : r' = rA := congrArg Subtype.val (hcompOf_inj hCeq)
            exact hreq ▸ hw_cl'
          let C_B := C.filter fun w => w.1.1 ∉ A
          have hCB_card : c - (clOf GA rA).length ≤ C_B.card := by
            have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := fun w => w.1.1 ∈ A)
            have hCA_le : (C.filter fun w => w.1.1 ∈ A).card ≤ (clOf GA rA).length := by
              have hinj : ((C.filter fun w => w.1.1 ∈ A).image (fun w => w.1.1)).card =
                  (C.filter fun w => w.1.1 ∈ A).card :=
                Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (Subtype.ext h))
              have hsub : (C.filter fun w => w.1.1 ∈ A).image (fun w => w.1.1) ⊆
                  (clOf GA rA).toFinset := by
                intro x hx
                obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
                exact List.mem_toFinset.mpr
                  (hC_A_sub w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2)
              rw [← hinj, ← List.toFinset_card_of_nodup (clOf_nodup hAnd rA)]
              exact Finset.card_le_card hsub
            have hCcard := (hPcl C hCP).2
            change (C.filter fun w => w.1.1 ∈ A).card + C_B.card = C.card at hsplit
            omega
          have hCB_ne : C_B.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨w₀, hw₀CB⟩ := hCB_ne
          have hw₀C := (Finset.mem_filter.mp hw₀CB).1
          have hw₀notA := (Finset.mem_filter.mp hw₀CB).2
          obtain ⟨b, hw₀cl, hallcl⟩ := hC_B_unique C hCP w₀ hw₀C hw₀notA
          refine ⟨b, ⟨w₀, by simpa [hi] using hw₀C, hw₀notA, hw₀cl⟩, ?_⟩
          dsimp only [disjointUCVDEntry]
          simp only [hi, ↓reduceIte, getD_eq_getElem_of_lt _ _ hi, getD_eq_getElem_of_lt _ _ b.isLt,
            decide_eq_true_eq]
          -- Every `w ∈ C_B` has `isTypeClique G GA A rA w.1.1 = true`
          have hsubB : C_B.image (fun w => w.1.1) ⊆
              ((clOf GB (repsB[b.val]'b.isLt)).filter (isTypeClique G GA A rA)).toFinset := by
            intro x hx
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
            have hwC := (Finset.mem_filter.mp hw).1
            have hwnotA := (Finset.mem_filter.mp hw).2
            refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hallcl w hwC hwnotA, ?_⟩)
            have hwU : w.1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
            obtain ⟨_, hrAC⟩ := hcompOf_sub ⟨rA, hrA_rep⟩ rA (mem_clOf_self GA rA)
            have hwrA : G.toSimpleGraph.Adj w.1.1 rA :=
              (hPcl C hCP).1 hwC hrAC
                (fun h => hwnotA (by rw [congrArg (fun z => z.1.1) h]; exact hrAA))
            rcases type_of_vertex_in_cluster hAsub hclA hAU hclU w.1.2 hwU hwnotA with hN | ⟨r',
              hr'_rep, htc⟩
            · exact absurd hwrA ((isTypeNone_eq_true_iff G A w.1.1).mp hN rA hrAA)
            · have hrA_in_r' := ((isTypeClique_eq_true_iff G GA A r' w.1.1).mp htc rA hrAA).mp hwrA
              have hreq : r' = rA := by
                by_contra hne
                exact clOf_disjoint_of_ne_reps hclA hr'_rep hrA_rep hne rA hrA_in_r'
                  (mem_clOf_self GA rA)
              exact hreq ▸ htc
          have hinjB : (C_B.image (fun w => w.1.1)).card = C_B.card :=
            Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (Subtype.ext h))
          have hle := Finset.card_le_card hsubB
          rw [hinjB, List.toFinset_card_of_nodup ((clOf_nodup hndB _).filter _)] at hle
          exact le_trans hCB_card hle
        · let C := (eNew ⟨i.val - smallA.length, by omega⟩).1
          have hC_new : C ∈ P_new := (eNew ⟨i.val - smallA.length, by omega⟩).2
          have hCP : C ∈ P := (Finset.mem_sdiff.mp hC_new).1
          have hCnotPA : C ∉ P_A := (Finset.mem_sdiff.mp hC_new).2
          -- Every `w ∈ C` has `w.1.1 ∉ A` and `isTypeNone G A w.1.1 = true`
          have hC_disjA : ∀ w ∈ C, w.1.1 ∉ A := by
            intro w hw hwA
            obtain ⟨r', ⟨hr'_rep, hw_cl'⟩, _⟩ := exists_unique_rep hclA hwA
            obtain ⟨_, hwC'⟩ := hcompOf_sub ⟨r', hr'_rep⟩ w.1.1 hw_cl'
            have hCeq : compOf ⟨r', hr'_rep⟩ = C := by
              by_contra hne
              exact Finset.disjoint_left.mp (hPdisj _ (hcompOf_mem _) _ hCP hne) hwC' hw
            exact hCnotPA (hCeq ▸ Finset.mem_image.mpr ⟨⟨r', hr'_rep⟩, Finset.mem_univ _, rfl⟩)
          have hC_ne : C.Nonempty := Finset.card_pos.mp (by rw [(hPcl C hCP).2]; exact hcpos)
          obtain ⟨w₀, hw₀C⟩ := hC_ne
          obtain ⟨b, hw₀cl, hallcl⟩ := hC_B_unique C hCP w₀ hw₀C (hC_disjA w₀ hw₀C)
          refine ⟨b, ⟨w₀, by simpa [hi] using hw₀C, hC_disjA w₀ hw₀C, hw₀cl⟩, ?_⟩
          dsimp only [disjointUCVDEntry]
          simp only [hi, i.isLt, ↓reduceIte, getD_eq_getElem_of_lt _ _ b.isLt, decide_eq_true_eq]
          have hsubC : C.image (fun w => w.1.1) ⊆
              ((clOf GB (repsB[b.val]'b.isLt)).filter (isTypeNone G A)).toFinset := by
            intro x hx
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
            refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hallcl w hw (hC_disjA w hw), ?_⟩)
            rw [isTypeNone_eq_true_iff]
            intro a haA hwa
            have haY : (⟨a, hAsub a haA⟩ : {v // v ∈ G.vertices}) ∉ Y := fun h => hYA _ h haA
            obtain ⟨C', hC'P, hwC', haC'⟩ := hPedge w ⟨⟨a, hAsub a haA⟩, haY⟩ hwa
            have hCeq : C' = C := by
              by_contra hne
              exact Finset.disjoint_left.mp (hPdisj C' hC'P C hCP hne) hwC' hw
            exact hC_disjA ⟨⟨a, hAsub a haA⟩, haY⟩ (hCeq ▸ haC') haA
          have hinjC : (C.image (fun w => w.1.1)).card = C.card :=
            Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (Subtype.ext h))
          have hle := Finset.card_le_card hsubC
          rw [hinjC, (hPcl C hCP).2,
            List.toFinset_card_of_nodup ((clOf_nodup hndB _).filter _)] at hle
          exact hle
      let matchB : Fin pNeed → Fin q := fun i => (hmatch_exist i).choose
      have hmatchB_inj : Function.Injective matchB := by
        intro i₁ i₂ heq
        by_contra hne
        obtain ⟨w₁, hw₁C, hw₁notA, hw₁cl⟩ := (hmatch_exist i₁).choose_spec.1
        obtain ⟨w₂, hw₂C, hw₂notA, hw₂cl⟩ := (hmatch_exist i₂).choose_spec.1
        dsimp only [matchB] at heq
        rw [← heq] at hw₂cl
        -- The two cliques `C₁, C₂ ∈ P` are DISTINCT!
        let C₁ := if hi₁ : i₁.val < smallA.length then
            compOf ⟨smallA[i₁.val]'hi₁, (List.mem_filter.mp (List.getElem_mem hi₁)).1⟩
          else (eNew ⟨i₁.val - smallA.length, by omega⟩).1
        let C₂ := if hi₂ : i₂.val < smallA.length then
            compOf ⟨smallA[i₂.val]'hi₂, (List.mem_filter.mp (List.getElem_mem hi₂)).1⟩
          else (eNew ⟨i₂.val - smallA.length, by omega⟩).1
        have hC₁P : C₁ ∈ P := by
          dsimp only [C₁]; split_ifs
          · exact hcompOf_mem _
          · exact (Finset.mem_sdiff.mp (eNew _).2).1
        have hC₂P : C₂ ∈ P := by
          dsimp only [C₂]; split_ifs
          · exact hcompOf_mem _
          · exact (Finset.mem_sdiff.mp (eNew _).2).1
        have hC_ne : C₁ ≠ C₂ := by
          intro hCeq
          dsimp only [C₁, C₂] at hCeq
          split_ifs at hCeq with hi₁ hi₂ hi₃
          · have hr := congrArg Subtype.val (hcompOf_inj hCeq)
            have := (List.Nodup.getElem_inj_iff ((repsOf_nodup hAnd).filter _)).mp hr
            exact hne (Fin.ext this)
          · have hmem : C₁ ∈ P_A := by
              dsimp only [C₁]; simp only [hi₁, ↓reduceDIte]
              exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            have hnot : (eNew ⟨i₂.val - smallA.length, by omega⟩).1 ∉ P_A :=
              (Finset.mem_sdiff.mp (eNew _).2).2
            exact hnot (hCeq ▸
              (by dsimp only [C₁] at hmem; simpa only [hi₁, ↓reduceDIte] using hmem))
          · have hmem : C₂ ∈ P_A := by
              dsimp only [C₂]; simp only [hi₃, ↓reduceDIte]
              exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            have hnot : (eNew ⟨i₁.val - smallA.length, by omega⟩).1 ∉ P_A :=
              (Finset.mem_sdiff.mp (eNew _).2).2
            exact hnot (hCeq.symm ▸
              (by dsimp only [C₂] at hmem; simpa only [hi₃, ↓reduceDIte] using hmem))
          · have := congrArg Fin.val (eNew.injective (Subtype.ext hCeq))
            dsimp only at this
            exact hne (Fin.ext (by omega))
        have hw₁w₂_ne : w₁ ≠ w₂ := fun h =>
          Finset.disjoint_left.mp (hPdisj C₁ hC₁P C₂ hC₂P hC_ne) hw₁C (h ▸ hw₂C)
        have hw₁B : w₁.1.1 ∈ B := List.mem_filter.mpr ⟨w₁.1.2, by simp [hw₁notA]⟩
        have hw₂B : w₂.1.1 ∈ B := List.mem_filter.mpr ⟨w₂.1.2, by simp [hw₂notA]⟩
        have hadjG : G.toSimpleGraph.Adj w₁.1.1 w₂.1.1 :=
          (inducedSubgraphList_adj_iff G B hw₁B hw₂B).mp
            (clOf_isClique hclB ((mem_repsOf_iff _).mp (List.getElem_mem _)).1 hw₁cl hw₂cl
              (fun h => hw₁w₂_ne (Subtype.ext (Subtype.ext h))))
        obtain ⟨C', hC'P, hw₁C', hw₂C'⟩ := hPedge w₁ w₂ hadjG
        have h1 : C' = C₁ := by
          by_contra hne1
          exact Finset.disjoint_left.mp (hPdisj C' hC'P C₁ hC₁P hne1) hw₁C' hw₁C
        have h2 : C' = C₂ := by
          by_contra hne2
          exact Finset.disjoint_left.mp (hPdisj C' hC'P C₂ hC₂P hne2) hw₂C' hw₂C
        exact hC_ne (h1.symm.trans h2)
      have hNeedLe : pNeed ≤ q := by
        have := Fintype.card_le_of_injective matchB hmatchB_inj
        simpa using this
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, hallLe⟩, hRepsALe⟩, hNeedLe⟩, ?_⟩
      rw [BipartitePerfectMatching.decider_eq_true_iff, disjointUCVDMatrix,
        BipartitePerfectMatching.mem_iff_of_length_eq (flatMap_range_map_length q _)]
      obtain ⟨σ, hσ⟩ := exists_perm_extending_inj hNeedLe matchB hmatchB_inj
      refine ⟨σ, fun i => ?_⟩
      dsimp only [BipartitePerfectMatching.graph, BipartitePerfectMatching.adj]
      rw [flatMap_range_map_getD q _ i.isLt (σ i).isLt]
      by_cases hi : i.val < pNeed
      · have hσi : σ i = matchB ⟨i.val, hi⟩ := hσ ⟨i.val, hi⟩
        rw [hσi]
        exact (hmatch_exist ⟨i.val, hi⟩).choose_spec.2
      · change disjointUCVDEntry G GA GB A smallA repsB c pNeed i.val (σ i).val = true
        dsimp only [disjointUCVDEntry]
        have hns : ¬ i.val < smallA.length := by omega
        simp only [hns, hi, ↓reduceIte]

end Papers.arxiv_2404_10023
