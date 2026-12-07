module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Breandan Considine, "A Tree Sampler for
   Bounded Context-Free Languages", arXiv:2408.01849, https://arxiv.org/abs/2408.01849. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_01849.MatrixCYK
public import Papers.arxiv_2408_01849.WithReplacement

/-!
# Modular Pairing (`φ`), Uniform Sampling Without Replacement, and Dyck Witnesses

This module formalizes Section 2.2 (`main.tex:702-734`) of Breandan Considine, *A Tree Sampler for
Bounded Context-Free Languages* (`arXiv:2408.01849`), together with formalization-note
counterexamples for the literal `eq:pairing` formulas (`main.tex:708-711`) and unconditional
non-degenerate joint non-vacuity witnesses on the paper's Dyck CNF grammar (`main.tex:542`).

## Main definitions

* `Papers.arxiv_2408_01849.prefixCount`, `findBucket`, `decode`, `decodeZMod`: the sharp
  repaired exclusive prefix sum `F`, bucket lookup `F⁻¹`, and modular pairing / unranking function
  `φ : 𝕋₂ → Fin |T| → BTree` (and `ZMod |T|` bridge) (`main.tex:702-716`).
* `Papers.arxiv_2408_01849.BCFLTree`, `bcflTreeEquiv`, `bcflTreeEquivZMod`: explicit bijections
  between `Fin |F|` (resp. `ZMod |F|`) and the set of all valid BCFL parse trees.
* `Papers.arxiv_2408_01849.modularCyclePerm`: full-cycle modular PRNG permutation
  `j ↦ (a * j + c) mod N` on `Fin N` for `Nat.Coprime a N` (`main.tex:733`).

## Main results

* `Papers.arxiv_2408_01849.findBucket_eq_sInf` and `decode_eq_bucket_formula`: equivalence of
  the computable decoder with the repaired `F`, `F⁻¹`, `q`, `q₁`, `q₂` equations.
* `Papers.arxiv_2408_01849.decode_eq_allTrees_getElem`, `decode_injective`,
  `decode_surjective_allTrees`: exact indexing, injectivity, and surjectivity of `decode`.
* `Papers.arxiv_2408_01849.uniform_map_decode_eq_uniformOfFinset`,
  `uniform_map_decode_eq_sampleWithReplacement`, `decode_perm_bijective`, and
  `uniform_without_replacement_k`: exact uniform single-tree sampling, exhaustive full-cycle
  enumeration without repeats, and exact uniform `k`-sampling without replacement
  (`main.tex:702,733`).
* `Papers.arxiv_2408_01849.literal_pairing_residual_nonpos` and
  `literal_pairing_dyck_counterexample`: public counterexamples demonstrating the off-by-one/sign
  issue in the literal `main.tex:708-711` equations.
* `Papers.arxiv_2408_01849.dyckCNF_joint_nonvacuity`: unconditional joint non-vacuity witness
  on the paper's Dyck CNF grammar (`main.tex:542`).
-/

public section

namespace Papers.arxiv_2408_01849

open Cslib ENNReal NNReal

/-! ### Prefix Counts, Bucket Lookup, and Repaired Modular Pairing `φ` (`main.tex:702-716`) -/

/-- Exclusive prefix sum `F(k) = ∑_{j < k} |l_j| · |r_j|` of child-pair tree counts (the sharp
repair of `main.tex:708-711`). -/
@[expose] def prefixCount {α : Type*} (cs : List (ParseForest α × ParseForest α)) (k : ℕ) : ℕ :=
  ((cs.take k).map fun p ↦ p.1.treeCount * p.2.treeCount).sum

/-- `prefixCount cs 0 = 0`. -/
@[simp] theorem prefixCount_zero {α : Type*} (cs : List (ParseForest α × ParseForest α)) :
    prefixCount cs 0 = 0 := rfl

/-- `prefixCount cs cs.length = ParseForest.treeCountList cs`. -/
theorem prefixCount_length {α : Type*} (cs : List (ParseForest α × ParseForest α)) :
    prefixCount cs cs.length = ParseForest.treeCountList cs := by
  rw [prefixCount, List.take_length, ParseForest.treeCountList_eq_sum_map]

/-- Recurrence for `prefixCount` on a `cons` list. -/
theorem prefixCount_cons_succ {α : Type*} (p : ParseForest α × ParseForest α)
    (rest : List (ParseForest α × ParseForest α)) (k : ℕ) :
    prefixCount (p :: rest) (k + 1) = p.1.treeCount * p.2.treeCount + prefixCount rest k := by
  simp [prefixCount]

/-- One-step increment of `prefixCount` at an in-bounds index `m < cs.length`. -/
theorem prefixCount_succ_of_lt {α : Type*} (cs : List (ParseForest α × ParseForest α))
    {m : ℕ} (hm : m < cs.length) :
    prefixCount cs (m + 1) =
      prefixCount cs m + (cs[m]'hm).1.treeCount * (cs[m]'hm).2.treeCount := by
  simp only [prefixCount, List.take_add_one, List.getElem?_eq_getElem hm,
    Option.toList_some, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

/-- `prefixCount` is monotone in `k`. -/
theorem prefixCount_mono {α : Type*} (cs : List (ParseForest α × ParseForest α))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : prefixCount cs k₁ ≤ prefixCount cs k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases hm : m < cs.length
    · rw [prefixCount_succ_of_lt cs hm]
      exact Nat.le_add_right _ _
    · have hge : cs.length ≤ m := Nat.le_of_not_lt hm
      simp only [prefixCount, List.take_of_length_le hge,
        List.take_of_length_le (Nat.le_succ_of_le hge), le_refl]

/-- Bucket index `t` for an index `i < treeCountList cs`, uniquely characterized by
`prefixCount cs t ≤ i < prefixCount cs (t + 1)`. -/
@[expose] def findBucket {α : Type*} : List (ParseForest α × ParseForest α) → ℕ → ℕ
  | [], _ => 0
  | (l, r) :: rest, i =>
      if i < l.treeCount * r.treeCount then 0
      else findBucket rest (i - l.treeCount * r.treeCount) + 1

/-- `findBucket cs i` is in bounds whenever `i < treeCountList cs`. -/
theorem findBucket_lt {α : Type*} :
    ∀ (cs : List (ParseForest α × ParseForest α)) {i : ℕ},
      i < ParseForest.treeCountList cs → findBucket cs i < cs.length
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | (l, r) :: rest, i, hi => by
    rw [findBucket]
    split_ifs with hlt
    · exact Nat.zero_lt_succ _
    · simp only [ParseForest.treeCountList] at hi
      exact Nat.succ_lt_succ (findBucket_lt rest (by omega))

/-- Lower bound `prefixCount cs (findBucket cs i) ≤ i`. -/
theorem prefixCount_findBucket_le {α : Type*} :
    ∀ (cs : List (ParseForest α × ParseForest α)) (i : ℕ),
      prefixCount cs (findBucket cs i) ≤ i
  | [], _ => Nat.zero_le _
  | (l, r) :: rest, i => by
    rw [findBucket]
    split_ifs with hlt
    · simp
    · rw [prefixCount_cons_succ]
      have ih := prefixCount_findBucket_le rest (i - l.treeCount * r.treeCount)
      change l.treeCount * r.treeCount +
          prefixCount rest (findBucket rest (i - l.treeCount * r.treeCount)) ≤ i
      omega

/-- Upper bound `i < prefixCount cs (findBucket cs i + 1)` whenever `i < treeCountList cs`. -/
theorem lt_prefixCount_findBucket_succ {α : Type*} :
    ∀ (cs : List (ParseForest α × ParseForest α)) {i : ℕ},
      i < ParseForest.treeCountList cs → i < prefixCount cs (findBucket cs i + 1)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | (l, r) :: rest, i, hi => by
    rw [findBucket]
    split_ifs with hlt
    · simpa [prefixCount] using hlt
    · rw [prefixCount_cons_succ]
      simp only [ParseForest.treeCountList] at hi
      have ih :=
        lt_prefixCount_findBucket_succ rest (i := i - l.treeCount * r.treeCount) (by omega)
      change i < l.treeCount * r.treeCount +
          prefixCount rest (findBucket rest (i - l.treeCount * r.treeCount) + 1)
      omega

/-- Infimum characterization matching the repaired `F⁻¹` formula (`main.tex:709`):
`findBucket cs i = sInf { x : ℕ | i < prefixCount cs (x + 1) }`. -/
theorem findBucket_eq_sInf {α : Type*} (cs : List (ParseForest α × ParseForest α)) {i : ℕ}
    (hi : i < ParseForest.treeCountList cs) :
    findBucket cs i = sInf {x : ℕ | i < prefixCount cs (x + 1)} := by
  have hmem : findBucket cs i ∈ {x : ℕ | i < prefixCount cs (x + 1)} :=
    lt_prefixCount_findBucket_succ cs hi
  apply le_antisymm
  · refine le_csInf ⟨findBucket cs i, hmem⟩ ?_
    intro x hx
    by_contra hlt
    have hxle : x + 1 ≤ findBucket cs i := by omega
    have h1 : prefixCount cs (x + 1) ≤ prefixCount cs (findBucket cs i) :=
      prefixCount_mono cs hxle
    have h2 : prefixCount cs (findBucket cs i) ≤ i := prefixCount_findBucket_le cs i
    have hx' : i < prefixCount cs (x + 1) := hx
    omega
  · exact Nat.sInf_le hmem

/-- Residual bound `i - prefixCount cs (findBucket cs i) < |l_t| · |r_t|`. -/
theorem sub_prefixCount_findBucket_lt {α : Type*}
    (cs : List (ParseForest α × ParseForest α)) {i : ℕ}
    (hi : i < ParseForest.treeCountList cs) :
    let ht : findBucket cs i < cs.length := findBucket_lt cs hi
    i - prefixCount cs (findBucket cs i) <
      (cs[findBucket cs i]'ht).1.treeCount * (cs[findBucket cs i]'ht).2.treeCount := by
  intro ht
  have hlo := prefixCount_findBucket_le cs i
  have hhi := lt_prefixCount_findBucket_succ cs hi
  rw [prefixCount_succ_of_lt cs ht] at hhi
  omega

mutual
  /-- Repaired modular pairing / unranking function `φ : (T : 𝕋₂) → Fin |T| → BTree`
  (`main.tex:702-716`), decoding an integer index `i < |T|` lazily into the `i`-th binary tree in
  `T`. -/
  @[expose] def decode {α : Type*} : (T : ParseForest α) → Fin T.treeCount → BTree α
    | .mk r [], _ => .leaf r
    | .mk r (p :: rest), i => decodeFromList r (p :: rest) i.val i.isLt

  /-- Auxiliary bucket-unranking decoder across a list of child pairs. -/
  @[expose] def decodeFromList {α : Type*} (r : α) :
      (cs : List (ParseForest α × ParseForest α)) → (i : ℕ) →
        i < ParseForest.treeCountList cs → BTree α
    | [], _, hi => absurd hi (Nat.not_lt_zero _)
    | (l, t) :: rest, i, hi =>
        if hlt : i < l.treeCount * t.treeCount then
          have hrPos : 0 < t.treeCount := ParseForest.treeCount_pos t
          let q₁ : Fin l.treeCount :=
            ⟨i / t.treeCount, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let q₂ : Fin t.treeCount := ⟨i % t.treeCount, Nat.mod_lt i hrPos⟩
          .branch r (decode l q₁) (decode t q₂)
        else
          decodeFromList r rest (i - l.treeCount * t.treeCount)
            (by simp only [ParseForest.treeCountList] at hi; omega)
end

private lemma decode_branch_congr {α : Type*} (r : α)
    {lr₁ lr₂ : ParseForest α × ParseForest α} (hlr : lr₁ = lr₂)
    {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (h₁ : q₁ < lr₁.1.treeCount * lr₁.2.treeCount)
    (h₂ : q₂ < lr₂.1.treeCount * lr₂.2.treeCount) :
    BTree.branch r
      (decode lr₁.1 ⟨q₁ / lr₁.2.treeCount, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩)
      (decode lr₁.2 ⟨q₁ % lr₁.2.treeCount, Nat.mod_lt q₁ lr₁.2.treeCount_pos⟩) =
    BTree.branch r
      (decode lr₂.1 ⟨q₂ / lr₂.2.treeCount, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩)
      (decode lr₂.2 ⟨q₂ % lr₂.2.treeCount, Nat.mod_lt q₂ lr₂.2.treeCount_pos⟩) := by
  subst hlr hq
  rfl

/-- Explicit bucket-index formula for `decode`, showing exact agreement with the repaired
`F`, `F⁻¹`, `q = i - F(t)`, `q₁ = ⌊q / |r|⌋`, `q₂ = q mod |r|` equations (`main.tex:708-714`). -/
theorem decode_eq_bucket_formula {α : Type*} (r : α)
    (p : ParseForest α × ParseForest α) (rest : List (ParseForest α × ParseForest α))
    (i : Fin (ParseForest.mk r (p :: rest)).treeCount) :
    let cs := p :: rest
    let t := findBucket cs i.val
    let ht : t < cs.length := findBucket_lt cs i.isLt
    let lr := cs[t]'ht
    let q := i.val - prefixCount cs t
    let hq : q < lr.1.treeCount * lr.2.treeCount := sub_prefixCount_findBucket_lt cs i.isLt
    decode (.mk r (p :: rest)) i =
      .branch r
        (decode lr.1 ⟨q / lr.2.treeCount, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩)
        (decode lr.2 ⟨q % lr.2.treeCount, Nat.mod_lt q lr.2.treeCount_pos⟩) := by
  have haux : ∀ (cs : List (ParseForest α × ParseForest α)) (idx : ℕ)
      (hi : idx < ParseForest.treeCountList cs),
      let t := findBucket cs idx
      let ht : t < cs.length := findBucket_lt cs hi
      let lr := cs[t]'ht
      let q := idx - prefixCount cs t
      let hq : q < lr.1.treeCount * lr.2.treeCount := sub_prefixCount_findBucket_lt cs hi
      decodeFromList r cs idx hi =
        .branch r
          (decode lr.1 ⟨q / lr.2.treeCount, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩)
          (decode lr.2 ⟨q % lr.2.treeCount, Nat.mod_lt q lr.2.treeCount_pos⟩) := by
    intro cs
    induction cs with
    | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
    | cons x xs ih =>
      intro idx hi
      rcases x with ⟨l, rt⟩
      dsimp only
      by_cases hlt : idx < l.treeCount * rt.treeCount
      · simp only [decodeFromList, hlt, ↓reduceDIte]
        have hfb : findBucket ((l, rt) :: xs) idx = 0 := by simp [findBucket, hlt]
        refine decode_branch_congr r (lr₁ := (l, rt)) (q₁ := idx) ?_ ?_
          hlt (sub_prefixCount_findBucket_lt ((l, rt) :: xs) hi)
        · simp [hfb]
        · simp [hfb]
      · simp only [decodeFromList, hlt, ↓reduceDIte]
        have hi' : idx - l.treeCount * rt.treeCount < ParseForest.treeCountList xs := by
          simp only [ParseForest.treeCountList] at hi; omega
        have hrec := ih (idx - l.treeCount * rt.treeCount) hi'
        dsimp only at hrec
        rw [hrec]
        have hfb : findBucket ((l, rt) :: xs) idx =
            findBucket xs (idx - l.treeCount * rt.treeCount) + 1 := by
          simp [findBucket, hlt]
        refine decode_branch_congr r ?_ ?_
          (sub_prefixCount_findBucket_lt xs hi')
          (sub_prefixCount_findBucket_lt ((l, rt) :: xs) hi)
        · simp [hfb]
        · rw [hfb, prefixCount_cons_succ]; dsimp only; omega
  exact haux (p :: rest) i.val i.isLt

private lemma length_flatMap_map_prod {α β γ : Type*}
    (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun a ↦ ys.map fun b ↦ f a b).length = xs.length * ys.length := by
  rw [List.length_flatMap]
  have hmap : (xs.map fun a ↦ (ys.map fun b ↦ f a b).length) =
      List.replicate xs.length ys.length := by
    apply List.ext_getElem
    · simp
    · intro k _ _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma getElem_flatMap_map_prod {α β γ : Type*}
    (xs : List α) (ys : List β) (f : α → β → γ)
    (i : ℕ) (hi : i < xs.length * ys.length) :
    have hyPos : 0 < ys.length := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    (xs.flatMap fun a ↦ ys.map fun b ↦ f a b)[i]'(by
      rw [length_flatMap_map_prod]; exact hi) =
      f (xs[i / ys.length]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
        (ys[i % ys.length]'(Nat.mod_lt i hyPos)) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    intro hyPos
    simp only [List.flatMap_cons]
    by_cases hlt : i < ys.length
    · rw [List.getElem_append_left (by simp [hlt])]
      simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    · have hge : ys.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by simp [hge])]
      have hi' : i - ys.length < xs.length * ys.length := by
        simp only [List.length_cons, Nat.add_mul, one_mul] at hi
        omega
      have hdiv : i / ys.length = (i - ys.length) / ys.length + 1 := by
        have h1 : i = ys.length + (i - ys.length) := by omega
        conv_lhs => rw [h1, Nat.add_div_left _ hyPos]
      have hmod : i % ys.length = (i - ys.length) % ys.length := by
        have h1 : i = ys.length + (i - ys.length) := by omega
        conv_lhs => rw [h1, Nat.add_mod_left]
      have hrec := ih (i - ys.length) hi'
      simp only [List.length_map]
      rw [hrec]
      congr 1
      · simp [hdiv]
      · simp [hmod]

mutual
  /-- Master unranking theorem: `decode T i` returns the exact `i`-th concrete binary tree in
  `T.allTrees`. -/
  theorem decode_eq_allTrees_getElem {α : Type*} :
      ∀ (T : ParseForest α) (i : Fin T.treeCount),
        decode T i = T.allTrees[i.val]'(by rw [ParseForest.allTrees_length]; exact i.isLt)
    | .mk r [], ⟨i, hi⟩ => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rfl
    | .mk r (p :: rest), ⟨i, hi⟩ => decodeFromList_eq_allTreesList_getElem r (p :: rest) i hi

  /-- Helper proving `decodeFromList` matches `allTreesList[i]`. -/
  theorem decodeFromList_eq_allTreesList_getElem {α : Type*} (r : α) :
      ∀ (cs : List (ParseForest α × ParseForest α)) (i : ℕ)
        (hi : i < ParseForest.treeCountList cs),
        decodeFromList r cs i hi =
          (ParseForest.allTreesList r cs)[i]'(by
            rw [ParseForest.allTreesList_length]; exact hi)
    | [], _, hi => absurd hi (Nat.not_lt_zero _)
    | (l, t) :: rest, i, hi => by
      rw [decodeFromList]
      have hblockLen : (l.allTrees.flatMap fun b₁ ↦ t.allTrees.map fun b₂ ↦
          BTree.branch r b₁ b₂).length = l.treeCount * t.treeCount := by
        rw [length_flatMap_map_prod, ParseForest.allTrees_length, ParseForest.allTrees_length]
      split_ifs with hlt
      · simp only [ParseForest.allTreesList]
        rw [List.getElem_append_left (by omega)]
        have hprod := getElem_flatMap_map_prod l.allTrees t.allTrees (BTree.branch r) i
          (by rw [ParseForest.allTrees_length, ParseForest.allTrees_length]; exact hlt)
        rw [hprod, decode_eq_allTrees_getElem l, decode_eq_allTrees_getElem t]
        congr 1 <;> simp [ParseForest.allTrees_length]
      · simp only [ParseForest.allTreesList]
        rw [List.getElem_append_right (by omega)]
        have hi' : i - l.treeCount * t.treeCount < ParseForest.treeCountList rest := by
          simp only [ParseForest.treeCountList] at hi; omega
        rw [decodeFromList_eq_allTreesList_getElem r rest (i - l.treeCount * t.treeCount) hi']
        congr 1
        omega
end

/-- Every decoded tree belongs to `T.allTrees`. -/
theorem decode_mem_allTrees {α : Type*} (T : ParseForest α) (i : Fin T.treeCount) :
    decode T i ∈ T.allTrees := by
  rw [decode_eq_allTrees_getElem]
  exact List.getElem_mem _

/-- For any disjoint `ParseForest`, `decode T` is injective (`main.tex:702,733`). -/
theorem decode_injective {α : Type*} {T : ParseForest α} (hdisj : T.IsDisjointForest) :
    Function.Injective (decode T) := by
  intro i j hij
  rw [decode_eq_allTrees_getElem, decode_eq_allTrees_getElem] at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hdisj.nodup).mp hij)

/-- `decode T` surjects onto `T.allTrees`. -/
theorem decode_surjective_allTrees {α : Type*} (T : ParseForest α) {b : BTree α}
    (hb : b ∈ T.allTrees) : ∃ i : Fin T.treeCount, decode T i = b := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb
  refine ⟨⟨idx, by rwa [← ParseForest.allTrees_length]⟩, ?_⟩
  rw [decode_eq_allTrees_getElem]

/-! ### Bijections, Full-Cycle PRNGs, and Sampling Without Replacement (`main.tex:702,733`) -/

/-- The subtype of all valid CNF parse trees of `G` completing a porous string `σ`. -/
abbrev BCFLTree {T : Type*} (G : ChomskyNormalFormGrammar T) {n : ℕ}
    (σ : Fin n → Option T) : Type _ :=
  {b : BTree (ForestSym T G.NT) //
    IsParseTree G G.initial b ∧ ∃ σ' ∈ completionSet σ, b.yield = List.ofFn σ'}

/-- Exact bijection `Fin |F| ≃ BCFLTree G σ` induced by `decode F` (`main.tex:702-733`). -/
noncomputable def bcflTreeEquiv {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F) :
    Fin F.treeCount ≃ BCFLTree G σ :=
  have hsc := bcflForest_sound_and_complete G hn σ hF
  Equiv.ofBijective
    (fun i ↦ ⟨decode F i, (hsc.2 (decode F i)).mp (decode_mem_allTrees F i)⟩)
    ⟨fun i j hij ↦ decode_injective hsc.1 (congrArg Subtype.val hij),
      fun ⟨b, hb⟩ ↦ by
        obtain ⟨i, hi⟩ := decode_surjective_allTrees F ((hsc.2 b).mpr hb)
        exact ⟨i, Subtype.ext hi⟩⟩

/-- `ZMod |F|` version of `decode` matching the paper's domain `ℤ_{|T|}` (`main.tex:702,733`). -/
@[expose] def decodeZMod {α : Type*} (T : ParseForest α) (i : ZMod T.treeCount) : BTree α :=
  have : NeZero T.treeCount := ⟨Nat.ne_of_gt T.treeCount_pos⟩
  decode T ⟨i.val, ZMod.val_lt i⟩

/-- Exact bijection `ZMod |F| ≃ BCFLTree G σ` matching `φ : 𝕋₂ → ℤ_{|T|} → BTree`
(`main.tex:702`). -/
noncomputable def bcflTreeEquivZMod {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F) :
    ZMod F.treeCount ≃ BCFLTree G σ :=
  have : NeZero F.treeCount := ⟨Nat.ne_of_gt F.treeCount_pos⟩
  (ZMod.finEquiv F.treeCount).toEquiv.symm.trans (bcflTreeEquiv G hn σ hF)

/-- Uniform single-tree sampling via `decode` (`main.tex:702,733`): pushing forward the uniform
distribution on `Fin |T|` along `decode T` yields the exact uniform distribution on
`T.allTrees.toFinset`. -/
theorem uniform_map_decode_eq_uniformOfFinset {α : Type*} [DecidableEq α]
    (T : ParseForest α) (hdisj : T.IsDisjointForest) :
    have : Nonempty (Fin T.treeCount) := ⟨⟨0, T.treeCount_pos⟩⟩
    have hs : T.allTrees.toFinset.Nonempty := by
      have hpos : 0 < T.allTrees.length := by
        rw [ParseForest.allTrees_length]; exact T.treeCount_pos
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
      exact ⟨b, List.mem_toFinset.mpr hb⟩
    pmfMap (decode T) (uniformFintypePMF (Fin T.treeCount)) =
      uniformFinsetPMF T.allTrees.toFinset hs := by
  intro hne hs
  ext b
  by_cases hb : b ∈ T.allTrees
  · obtain ⟨i, rfl⟩ := decode_surjective_allTrees T hb
    rw [pmfMap_apply_of_injective (decode_injective hdisj),
      uniformFintypePMF_apply, Fintype.card_fin,
      uniformFinsetPMF_apply_of_mem hs (List.mem_toFinset.mpr hb), hdisj.card_toFinset]
  · have hnotRange : b ∉ Set.range (decode T) := by
      rintro ⟨j, rfl⟩
      exact hb (decode_mem_allTrees T j)
    rw [pmfMap_apply_of_notMem_range _ hnotRange,
      uniformFinsetPMF_apply_of_notMem hs (by simpa using hb)]

/-- Equivalence of with-replacement uniform sampling (`Γ` with count weights) and single-draw
unranking (`φ` on a uniform index in `Fin |T|`). -/
theorem uniform_map_decode_eq_sampleWithReplacement {α : Type*}
    (T : ParseForest α) (hdisj : T.IsDisjointForest) :
    have : Nonempty (Fin T.treeCount) := ⟨⟨0, T.treeCount_pos⟩⟩
    pmfMap (decode T) (uniformFintypePMF (Fin T.treeCount)) =
      sampleWithReplacement countWeight T := by
  classical
  intro _
  rw [uniform_map_decode_eq_uniformOfFinset T hdisj,
    sampleWithReplacement_countWeight_eq_uniform T hdisj]

/-- Concrete modular affine PRNG permutation `j ↦ (a * j + c) mod N` on `Fin N` whenever
`Nat.Coprime a N` (`main.tex:733`). When `a = 1` and `Nat.Coprime c N`, iterating this permutation
gives a full-cycle enumeration of `Fin N` (see `modularCyclePerm_one_fullCycle`). -/
noncomputable def modularCyclePerm (N a c : ℕ) (hN : 0 < N) (ha : Nat.Coprime a N) :
    Equiv.Perm (Fin N) :=
  let f : Fin N → Fin N := fun j ↦ ⟨(a * j.val + c) % N, Nat.mod_lt _ hN⟩
  Equiv.ofBijective f <| Finite.injective_iff_bijective.mp fun i j hij ↦ by
    have hmod : (a * i.val + c) % N = (a * j.val + c) % N := congrArg Fin.val hij
    have hcong : a * i.val ≡ a * j.val [MOD N] := by
      have h1 : a * i.val + c ≡ a * j.val + c [MOD N] := hmod
      exact Nat.ModEq.add_right_cancel' c h1
    have hijCong : i.val ≡ j.val [MOD N] := Nat.ModEq.cancel_left_of_coprime ha.symm hcong
    exact Fin.ext <| by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hijCong

private lemma modularCyclePerm_one_iterate (N c : ℕ) (hN : 0 < N) (j₀ : Fin N) (k : ℕ) :
    ((modularCyclePerm N 1 c hN (Nat.coprime_one_left N))^[k] j₀).val =
      (j₀.val + k * c) % N := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j₀.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (1 * ((modularCyclePerm N 1 c hN (Nat.coprime_one_left N))^[k] j₀).val + c) % N =
      (j₀.val + (k + 1) * c) % N
    rw [one_mul, ih, Nat.mod_add_mod, Nat.add_mul, one_mul, Nat.add_assoc]

/-- Full-cycle orbit property for `modularCyclePerm N 1 c` (`main.tex:733`): whenever
`Nat.Coprime c N`, iterating `j ↦ (j + c) mod N` for `k = 0, ..., N - 1` from any seed `j₀`
visits every element of `Fin N` bijectively. -/
theorem modularCyclePerm_one_fullCycle (N c : ℕ) (hN : 0 < N) (hc : Nat.Coprime c N)
    (j₀ : Fin N) :
    Function.Bijective
      (fun k : Fin N ↦ (modularCyclePerm N 1 c hN (Nat.coprime_one_left N))^[k.val] j₀) := by
  refine Finite.injective_iff_bijective.mp fun k₁ k₂ hk ↦ ?_
  have hval := congrArg Fin.val hk
  rw [modularCyclePerm_one_iterate, modularCyclePerm_one_iterate] at hval
  have hcong : j₀.val + k₁.val * c ≡ j₀.val + k₂.val * c [MOD N] := hval
  have hmul : k₁.val * c ≡ k₂.val * c [MOD N] := Nat.ModEq.add_left_cancel' j₀.val hcong
  have hkCong : k₁.val ≡ k₂.val [MOD N] := Nat.ModEq.cancel_right_of_coprime hc.symm hmul
  exact Fin.ext <| by
    rwa [Nat.ModEq, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hkCong

/-- Permutation PRNG decoding (`main.tex:733`): applying `decode F` to any permutation
`π : Equiv.Perm (Fin |F|)` (or iterating a full-cycle PRNG via `decode_fullCycle_bijective`)
enumerates every valid BCFL parse tree without repetition. -/
theorem decode_perm_bijective {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F) (π : Equiv.Perm (Fin F.treeCount)) :
    Function.Bijective (fun j : Fin F.treeCount ↦ bcflTreeEquiv G hn σ hF (π j)) :=
  (bcflTreeEquiv G hn σ hF).bijective.comp π.bijective

/-- Full-cycle PRNG enumeration (`main.tex:733`): iterating `j ↦ (j + c) mod |F|` with
`Nat.Coprime c |F|` from any seed `j₀` and lazily decoding via `bcflTreeEquiv` visits every valid
BCFL parse tree bijectively without repetition. -/
theorem decode_fullCycle_bijective {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n c : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F) (hc : Nat.Coprime c F.treeCount)
    (j₀ : Fin F.treeCount) :
    Function.Bijective (fun k : Fin F.treeCount ↦
      bcflTreeEquiv G hn σ hF
        ((modularCyclePerm F.treeCount 1 c F.treeCount_pos
          (Nat.coprime_one_left F.treeCount))^[k.val] j₀)) :=
  (bcflTreeEquiv G hn σ hF).bijective.comp
    (modularCyclePerm_one_fullCycle F.treeCount c F.treeCount_pos hc j₀)

/-- Exact uniform sampling **without replacement** of `k` distinct parse trees
(`main.tex:702,733`): sampling a uniform `k`-injection `Fin k ↪ Fin |F|` and lazily decoding it
via `bcflTreeEquiv` produces the exact uniform distribution over all ordered `k`-tuples of
pairwise distinct valid BCFL parse trees. -/
theorem uniform_without_replacement_k {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n k : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F) (hk : k ≤ F.treeCount) :
    let e := bcflTreeEquiv G hn σ hF
    have : Fintype (BCFLTree G σ) := Fintype.ofEquiv (Fin F.treeCount) e
    have : Nonempty (Fin k ↪ Fin F.treeCount) :=
      ⟨⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
    have : Nonempty (Fin k ↪ BCFLTree G σ) :=
      ⟨(Classical.arbitrary (Fin k ↪ Fin F.treeCount)).trans e.toEmbedding⟩
    pmfMap (fun f : Fin k ↪ Fin F.treeCount ↦ f.trans e.toEmbedding)
        (uniformFintypePMF (Fin k ↪ Fin F.treeCount)) =
      uniformFintypePMF (Fin k ↪ BCFLTree G σ) := by
  classical
  intro e _ _ _
  let E : (Fin k ↪ Fin F.treeCount) ≃ (Fin k ↪ BCFLTree G σ) :=
    Equiv.embeddingCongr (Equiv.refl (Fin k)) e
  have hE : (fun f : Fin k ↪ Fin F.treeCount ↦ f.trans e.toEmbedding) = E := by
    funext f
    ext j
    rfl
  rw [hE]
  exact uniformFintypePMF_map_equiv E

/-! ### Formalization Note: Counterexamples for Literal `eq:pairing` (`main.tex:708-711`) -/

/-- General discrepancy theorem for the literal `F⁻¹` and `q` formulas in `main.tex:709-710`:
defining `F⁻¹(u) = inf {x | u ≤ F(x)}` and `q = i - F(F⁻¹(i))` forces `i ≤ F(F⁻¹(i))` whenever
the set is nonempty, so the signed residual `(i : ℤ) - (F(F⁻¹(i)) : ℤ)` is always `≤ 0` (and
truncated natural subtraction `i - F(F⁻¹(i))` is identically `0`). -/
theorem literal_pairing_residual_nonpos (F : ℕ → ℕ) (i : ℕ) (h : ∃ x, i ≤ F x) :
    let t := sInf {x : ℕ | i ≤ F x}
    i ≤ F t ∧ (i : ℤ) - (F t : ℤ) ≤ 0 ∧ i - F t = 0 := by
  intro t
  have hmem : t ∈ {x : ℕ | i ≤ F x} := Nat.sInf_mem h
  have hle : i ≤ F t := hmem
  exact ⟨hle, by omega, Nat.sub_eq_zero_of_le hle⟩

/-- Concrete counterexample on the paper's own Dyck CNF grammar (`dyckCNF`, `main.tex:542`) for
the literal `eq:pairing` formulas (`main.tex:708-711`): on the length-6 all-holes porous string,
`bcflForest` produces a disjoint forest `F` with `|F| = 6` trees partitioned into 3 child buckets
of sizes `[2, 2, 2]`. Under the literal `F⁻¹(u) = inf {x | u ≤ F(x)}` and `q = i - F(F⁻¹(i))`:
1. Under inclusive prefix sums `F_incl(n) = ∑_{k ≤ n} |l_k|·|r_k|`, `i = 0` yields negative
   residual `q = -2 < 0`, and `i = 0` and `i = 2` collapse to the same bucket `t = 0` and same
   `ℕ`-residual `0` (breaking injectivity).
2. Under exclusive prefix sums `F_excl(n) = ∑_{k < n} |l_k|·|r_k|`, `i = 1` yields negative
   residual `q = -1 < 0`, and `i = 5` yields `t = 3 = children.length` (out of bounds for
   `children[t]`). -/
theorem literal_pairing_dyck_counterexample :
    let σ₆ : Fin 6 → Option DyckTerminal := fun _ ↦ none
    ∃ F : ParseForest (ForestSym DyckTerminal DyckCNFNT),
      bcflForest dyckCNF σ₆ = some F ∧
      F.treeCount = 6 ∧
      F.children.length = 3 ∧
      (F.children.map fun p ↦ p.1.treeCount * p.2.treeCount) = [2, 2, 2] ∧
      let F_incl := fun n ↦ prefixCount F.children (n + 1)
      let F_excl := fun n ↦ prefixCount F.children n
      let inv_incl := fun u ↦ sInf {x : ℕ | u ≤ F_incl x}
      let inv_excl := fun u ↦ sInf {x : ℕ | u ≤ F_excl x}
      inv_incl 0 = 0 ∧ (0 : ℤ) - (F_incl (inv_incl 0) : ℤ) = -2 ∧
      inv_incl 2 = 0 ∧ (2 - F_incl (inv_incl 2) = 0 - F_incl (inv_incl 0)) ∧
      inv_excl 1 = 1 ∧ (1 : ℤ) - (F_excl (inv_excl 1) : ℤ) = -1 ∧
      inv_excl 5 = F.children.length := by
  intro σ₆
  cases hF : bcflForest dyckCNF σ₆ with
  | none =>
    have h6 : (bcflForest dyckCNF σ₆).map ParseForest.treeCount = some 6 := by decide
    rw [hF] at h6
    cases h6
  | some F =>
    have hcnt : F.treeCount = 6 := by
      have h6 : (bcflForest dyckCNF σ₆).map ParseForest.treeCount = some 6 := by decide
      rw [hF] at h6
      exact Option.some.inj h6
    have hclen : F.children.length = 3 := by
      have h3 : (bcflForest dyckCNF σ₆).map (fun t ↦ t.children.length) = some 3 := by decide
      rw [hF] at h3
      exact Option.some.inj h3
    have hbuckets : (F.children.map fun p ↦ p.1.treeCount * p.2.treeCount) = [2, 2, 2] := by
      have hb : (bcflForest dyckCNF σ₆).map
          (fun t ↦ t.children.map fun p ↦ p.1.treeCount * p.2.treeCount) = some [2, 2, 2] := by
        decide
      rw [hF] at hb
      exact Option.some.inj hb
    have hpref : ∀ n, prefixCount F.children n = (([2, 2, 2] : List ℕ).take n).sum := by
      intro n
      rw [prefixCount, List.map_take, hbuckets]
    have hinv_incl0 : sInf {x : ℕ | 0 ≤ prefixCount F.children (x + 1)} = 0 := by
      apply le_antisymm (Nat.sInf_le (Nat.zero_le _)) (Nat.zero_le _)
    have hinv_incl2 : sInf {x : ℕ | 2 ≤ prefixCount F.children (x + 1)} = 0 := by
      have hmem : (0 : ℕ) ∈ {x : ℕ | 2 ≤ prefixCount F.children (x + 1)} := by
        change 2 ≤ prefixCount F.children 1
        rw [hpref 1]
        decide
      exact le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)
    have hinv_excl1 : sInf {x : ℕ | 1 ≤ prefixCount F.children x} = 1 := by
      have hmem : (1 : ℕ) ∈ {x : ℕ | 1 ≤ prefixCount F.children x} := by
        change 1 ≤ prefixCount F.children 1
        rw [hpref 1]
        decide
      apply le_antisymm (Nat.sInf_le hmem)
      refine le_csInf ⟨1, hmem⟩ fun x hx ↦ ?_
      cases x with
      | zero =>
        have hx' : 1 ≤ prefixCount F.children 0 := hx
        simp at hx'
      | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    have hinv_excl5 : sInf {x : ℕ | 5 ≤ prefixCount F.children x} = 3 := by
      have hmem : (3 : ℕ) ∈ {x : ℕ | 5 ≤ prefixCount F.children x} := by
        change 5 ≤ prefixCount F.children 3
        rw [hpref 3]
        decide
      apply le_antisymm (Nat.sInf_le hmem)
      refine le_csInf ⟨3, hmem⟩ fun x hx ↦ ?_
      have hx' : 5 ≤ prefixCount F.children x := hx
      rw [hpref x] at hx'
      by_contra hlt
      have hlt3 : x < 3 := Nat.lt_of_not_ge hlt
      match x, hlt3 with
      | 0, _ => simp at hx'
      | 1, _ => simp at hx'
      | 2, _ => simp at hx'
    refine ⟨F, rfl, hcnt, hclen, hbuckets, hinv_incl0, ?_, hinv_incl2, ?_, hinv_excl1, ?_, ?_⟩
    · dsimp only; rw [hinv_incl0, hpref 1]; decide
    · dsimp only; rw [hinv_incl2, hinv_incl0, hpref 1]; decide
    · dsimp only; rw [hinv_excl1, hpref 1]; decide
    · dsimp only; rw [hinv_excl5, hclen]

/-! ### Unconditional Non-Degenerate Joint Witness on `dyckCNF` (`main.tex:542`) -/

/-- Unconditional joint non-vacuity witness on the paper's own Dyck CNF grammar (`dyckCNF`,
`main.tex:542`):
* On the concrete string `((()))`, `cykTopRight dyckCNF` accepts and `dyckCNF.toCFG.language`
  agrees with `dyckCFG.language`.
* On the porous string `( ( _ _ ) )` of length 6, `bcflForest` yields a disjoint forest `F_wrap`
  with exact count `2` (the two completions `((()))` and `(()())`), exact width `6`, exact
  injective decoder `decode F_wrap`, and uniform `sampleWithReplacement` probability `1 / 2` on
  each tree.
* On the all-holes string `_ _ _ _ _ _` of length 6, `bcflForest` yields a disjoint forest
  `F_all` with exact count `6` (reflecting the 5 Dyck strings of length 6, with `()()()` having
  two distinct parse trees under `S → S S`). -/
theorem dyckCNF_joint_nonvacuity :
    let σ_wrap : Fin 6 → Option DyckTerminal :=
      ![some .lparen, some .lparen, none, none, some .rparen, some .rparen]
    let σ_all : Fin 6 → Option DyckTerminal := fun _ ↦ none
    let w_dyck : Fin 6 → DyckTerminal :=
      ![.lparen, .lparen, .lparen, .rparen, .rparen, .rparen]
    dyckCNF.toCFG.language = dyckCFG.language ∧
    dyckCNF.initial ∈ cykTopRight dyckCNF w_dyck ∧
    (∃ F_wrap : ParseForest (ForestSym DyckTerminal DyckCNFNT),
      bcflForest dyckCNF σ_wrap = some F_wrap ∧
      F_wrap.treeCount = 2 ∧
      F_wrap.IsDisjointForest ∧
      (∀ i : Fin F_wrap.treeCount, (decode F_wrap i).yield.length = 6) ∧
      Function.Injective (decode F_wrap) ∧
      ∀ b ∈ F_wrap.allTrees, sampleWithReplacement countWeight F_wrap b = (2 : ℝ≥0∞)⁻¹) ∧
    (∃ F_all : ParseForest (ForestSym DyckTerminal DyckCNFNT),
      bcflForest dyckCNF σ_all = some F_all ∧
      F_all.treeCount = 6 ∧
      F_all.IsDisjointForest) := by
  intro σ_wrap σ_all w_dyck
  have hwrap : ∃ F_wrap, bcflForest dyckCNF σ_wrap = some F_wrap ∧ F_wrap.treeCount = 2 := by
    cases h : bcflForest dyckCNF σ_wrap with
    | none =>
      have h2 : (bcflForest dyckCNF σ_wrap).map ParseForest.treeCount = some 2 := by decide
      rw [h] at h2; cases h2
    | some F_wrap =>
      refine ⟨F_wrap, rfl, ?_⟩
      have h2 : (bcflForest dyckCNF σ_wrap).map ParseForest.treeCount = some 2 := by decide
      rw [h] at h2
      exact Option.some.inj h2
  obtain ⟨F_wrap, hF_wrap, hCntWrap⟩ := hwrap
  have hall : ∃ F_all, bcflForest dyckCNF σ_all = some F_all ∧ F_all.treeCount = 6 := by
    cases h : bcflForest dyckCNF σ_all with
    | none =>
      have h6 : (bcflForest dyckCNF σ_all).map ParseForest.treeCount = some 6 := by decide
      rw [h] at h6; cases h6
    | some F_all =>
      refine ⟨F_all, rfl, ?_⟩
      have h6 : (bcflForest dyckCNF σ_all).map ParseForest.treeCount = some 6 := by decide
      rw [h] at h6
      exact Option.some.inj h6
  obtain ⟨F_all, hF_all, hCntAll⟩ := hall
  have hmemCYK : dyckCNF.initial ∈ cykTopRight dyckCNF w_dyck := by
    rw [mem_cykTopRight_iff dyckCNF (by omega) w_dyck]
    have hstr : List.ofFn w_dyck = [.lparen, .lparen, .lparen, .rparen, .rparen, .rparen] := by
      decide
    rw [hstr, dyckCNF_language_eq_dyckCFG]
    have h2 : [DyckTerminal.lparen, .rparen] ∈ dyckCFG.language := by
      rw [ContextFreeGrammar.mem_language_iff]
      exact ContextFreeGrammar.Produces.single
        ((ContextFreeGrammar.produces_nonterminal_iff (g := dyckCFG)).mpr
          ⟨⟨.S, [.terminal .lparen, .terminal .rparen]⟩, dyckCFG_mem_rules_pair, rfl, rfl⟩)
    have hwrapStep : ∀ u ∈ dyckCFG.language, [.lparen] ++ u ++ [.rparen] ∈ dyckCFG.language := by
      intro u hu
      rw [ContextFreeGrammar.mem_language_iff] at hu ⊢
      refine (ContextFreeGrammar.Produces.single
        ((ContextFreeGrammar.produces_nonterminal_iff (g := dyckCFG)).mpr
          ⟨⟨.S, [.terminal .lparen, .nonterminal .S, .terminal .rparen]⟩,
            dyckCFG_mem_rules_wrap, rfl, rfl⟩)).trans ?_
      have h1 : dyckCFG.Derives
          ([.terminal .lparen] ++ ([.nonterminal DyckCFGNT.S] ++ [.terminal .rparen]))
          ([.terminal .lparen] ++ (u.map .terminal ++ [.terminal .rparen])) :=
        ContextFreeGrammar.Derives.append (.refl _)
          (ContextFreeGrammar.Derives.append hu (.refl _))
      simpa [List.map_append, List.append_assoc] using h1
    exact hwrapStep _ (hwrapStep _ h2)
  have hdisjWrap := (bcflForest_sound_and_complete dyckCNF (by omega) σ_wrap hF_wrap).1
  have hdisjAll := (bcflForest_sound_and_complete dyckCNF (by omega) σ_all hF_all).1
  refine ⟨dyckCNF_language_eq_dyckCFG, hmemCYK,
    ⟨F_wrap, hF_wrap, hCntWrap, hdisjWrap, ?_, decode_injective hdisjWrap, ?_⟩,
    ⟨F_all, hF_all, hCntAll, hdisjAll⟩⟩
  · intro i
    exact bcflForest_exact_width dyckCNF (by omega) σ_wrap hF_wrap (decode_mem_allTrees F_wrap i)
  · intro b hb
    rw [sampleWithReplacement_countWeight_apply_of_mem F_wrap hdisjWrap hb, hCntWrap]
    norm_num

end Papers.arxiv_2408_01849
