module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan M. Cleary, Joseph Winjum, Jordan Dood,
   Shunsuke Inenaga, "Revisiting the Folklore Algorithm for Random Access to Grammar-Compressed
   Strings", arXiv:2407.08190, https://arxiv.org/abs/2407.08190. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_08190.BitVector
public import Papers.arxiv_2407_08190.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Algorithm 2: Modified Folklore Random Access (FRAS) for General SLPs

This module formalizes Section 3.2 and Algorithm 2 (`main.tex:434-465, 489-532`) of Cleary, Winjum,
Dood, and Inenaga (`arXiv:2407.08190`):

* Stable expansion-length sorting and renumbering (`SLP.orderByLength`, `main.tex:491-497, 515`),
  proving preservation of acyclicity, derived text, grammar size, height, CNF/RePair structure,
  and start-rule finality under `IsNoUselessRules`.
* Extended Folklore space formulas (c)–(d) (`main.tex:505-511`).
* The FRAS index (`FRASIndex`: unique lengths array `L`, rule-length bitvector `B_X`, start-rule
  bitvector `B_S`, and their Elias–Fano sparse bitvector representations, `main.tex:513-522`).
* Algorithm 2 (`modifiedFolkloreAccess`, `modifiedFolkloreSparseAccess`, end-to-end `frasAccess`,
  and derivation-tree substring extraction `frasSubstringAccess` per `main.tex:149-151`).
* Formalization Note 2: counterexample (`modifiedFolkloreLiteral1Based_counterexample`) showing
  that literal line 447 (`p ← p - select(B_S, r)`) is off by one under 1-based `select`
  (`main.tex:113, 407`), and is repaired by `p ← p - select(B_S, r) + 1` (equivalently
  `p ← p - select1Zero(B_S, r)` under SDSL's 0-based `select`).

## Main definitions

* `Papers.arxiv_2407_08190.SLP.orderByLength`: expansion-length-sorted renumbering of an `SLP`.
* `Papers.arxiv_2407_08190.ruleLengthBits`, `uniqueLengths`, `startPos`, `startRuleBits`,
  `FRASIndex`: the bitvectors `B_X`, `B_S` and unique-length array `L`.
* `Papers.arxiv_2407_08190.modifiedFolkloreTrace`, `modifiedFolkloreSparseTrace`,
  `modifiedFolkloreAccess`, `modifiedFolkloreSparseAccess`, `frasAccess`, `frasSubstringAccess`:
  Algorithm 2 and substring extraction.
* `Papers.arxiv_2407_08190.modifiedFolkloreLiteral1Based`, `abaCNF`: literal 1-based Algorithm 2
  and its counterexample grammar.

## Main results

* `Papers.arxiv_2407_08190.SLP.orderByLength_isLengthOrdered`, `SLP.orderByLength_text`,
  `SLP.orderByLength_size`, `SLP.orderByLength_height`: sorting/renumbering invariants.
* `Papers.arxiv_2407_08190.uniqueLengths_rank1_eq_expLen`: `L[rank(B_X, X_j)] = |expand j|`.
* `Papers.arxiv_2407_08190.weight_startRuleBits`, `select1Zero_startRuleBits`: `B_S` invariants.
* `Papers.arxiv_2407_08190.modifiedFolkloreAccess_eq`, `modifiedFolkloreSparseAccess_eq`,
  `frasAccess_eq`, `frasSubstringAccess_eq`: exact correctness of Algorithm 2 and FRAS.
* `Papers.arxiv_2407_08190.modifiedFolkloreLiteral1Based_counterexample`: disproof of literal
  1-based line 447.
-/

public section

namespace Papers.arxiv_2407_08190

universe u

variable {α : Type u}

/-! ### Rule Sorting and Renumbering (`main.tex:491-497, 515`) -/

namespace SLP

/-- Strict total key order on non-terminals: primary key `expLen`, tie-breaker original index. -/
@[expose] def ltKey (G : SLP α) (i j : Fin G.numRules) : Prop :=
  G.expLen i < G.expLen j ∨ (G.expLen i = G.expLen j ∧ i.val < j.val)

private instance instDecidableLtKey (G : SLP α) (i j : Fin G.numRules) :
    Decidable (G.ltKey i j) := by
  unfold ltKey
  infer_instance

private theorem ltKey_irrefl (G : SLP α) (i : Fin G.numRules) : ¬ G.ltKey i i := by
  unfold ltKey
  omega

private theorem ltKey_trans (G : SLP α) {i j k : Fin G.numRules}
    (hij : G.ltKey i j) (hjk : G.ltKey j k) : G.ltKey i k := by
  unfold ltKey at *
  omega

private theorem ltKey_trichotomous (G : SLP α) (i j : Fin G.numRules) :
    G.ltKey i j ∨ i = j ∨ G.ltKey j i := by
  unfold ltKey
  by_cases h1 : G.expLen i < G.expLen j
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : G.expLen j < G.expLen i
    · exact Or.inr (Or.inr (Or.inl h2))
    · have heq : G.expLen i = G.expLen j := by omega
      rcases Nat.lt_trichotomy i.val j.val with hlt | heqv | hgt
      · exact Or.inl (Or.inr ⟨heq, hlt⟩)
      · exact Or.inr (Or.inl (Fin.ext heqv))
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hgt⟩))

/-- Position of non-terminal `i` after stable sorting by expansion length: number of rules strictly
smaller under `ltKey`. -/
def rankKey (G : SLP α) (i : Fin G.numRules) : ℕ :=
  ((List.finRange G.numRules).filter fun j ↦ decide (G.ltKey j i)).length

private theorem rankKey_lt (G : SLP α) (i : Fin G.numRules) : G.rankKey i < G.numRules := by
  have hsub : (Finset.univ.filter fun j : Fin G.numRules ↦ G.ltKey j i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have hmem : i ∈ Finset.univ.filter fun j : Fin G.numRules ↦ G.ltKey j i := by
      rw [heq]; exact Finset.mem_univ i
    exact G.ltKey_irrefl i (Finset.mem_filter.mp hmem).2
  have hcard := Finset.card_lt_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have hlen_eq : G.rankKey i = (Finset.univ.filter fun j : Fin G.numRules ↦ G.ltKey j i).card := by
    unfold rankKey
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange G.numRules).filter _)]
    congr 1
    ext j
    simp
  omega

/-- Bijection mapping each original non-terminal index to its sorted index in `Fin G.numRules`. -/
def rankKeyFin (G : SLP α) (i : Fin G.numRules) : Fin G.numRules :=
  ⟨G.rankKey i, G.rankKey_lt i⟩

/-- `rankKeyFin` strictly respects `ltKey`. -/
theorem rankKeyFin_lt_of_ltKey (G : SLP α) {i j : Fin G.numRules} (h : G.ltKey i j) :
    (G.rankKeyFin i).val < (G.rankKeyFin j).val := by
  have hlen_eq : ∀ x : Fin G.numRules,
      (G.rankKeyFin x).val = (Finset.univ.filter fun k : Fin G.numRules ↦ G.ltKey k x).card := by
    intro x
    change G.rankKey x = _
    unfold rankKey
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange G.numRules).filter _)]
    congr 1
    ext k
    simp
  rw [hlen_eq i, hlen_eq j]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact G.ltKey_trans hk h
  · have hmem : i ∈ Finset.univ.filter fun k : Fin G.numRules ↦ G.ltKey k i := by
      rw [heq]; simp [h]
    exact G.ltKey_irrefl i (Finset.mem_filter.mp hmem).2

/-- `rankKeyFin` is injective. -/
theorem rankKeyFin_injective (G : SLP α) : Function.Injective G.rankKeyFin := by
  intro i j heq
  rcases G.ltKey_trichotomous i j with hlt | rfl | hgt
  · have := G.rankKeyFin_lt_of_ltKey hlt
    rw [heq] at this
    exact absurd this (Nat.lt_irrefl _)
  · rfl
  · have := G.rankKeyFin_lt_of_ltKey hgt
    rw [heq] at this
    exact absurd this (Nat.lt_irrefl _)

/-- `rankKeyFin` is surjective (bijective on `Fin G.numRules`). -/
theorem rankKeyFin_surjective (G : SLP α) : Function.Surjective G.rankKeyFin :=
  (Finite.injective_iff_surjective).mp G.rankKeyFin_injective

/-- Computable inverse of `rankKeyFin`: finds the unique original rule with sorted index `k`. -/
def invRankKey (G : SLP α) (k : Fin G.numRules) : Fin G.numRules :=
  ((List.finRange G.numRules).find? fun i ↦ decide (G.rankKeyFin i = k)).getD G.start

/-- `rankKeyFin (invRankKey k) = k`. -/
@[simp] theorem rankKeyFin_invRankKey (G : SLP α) (k : Fin G.numRules) :
    G.rankKeyFin (G.invRankKey k) = k := by
  obtain ⟨i, hi⟩ := G.rankKeyFin_surjective k
  unfold invRankKey
  cases hfind : (List.finRange G.numRules).find? fun j ↦ decide (G.rankKeyFin j = k) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp [hi] at hnone
  | some j =>
    have hsome := List.find?_some hfind
    simpa using hsome

/-- `invRankKey (rankKeyFin i) = i`. -/
@[simp] theorem invRankKey_rankKeyFin (G : SLP α) (i : Fin G.numRules) :
    G.invRankKey (G.rankKeyFin i) = i :=
  G.rankKeyFin_injective (G.rankKeyFin_invRankKey (G.rankKeyFin i))

/-- Map a grammar symbol through a non-terminal renaming `f`. -/
@[expose] def mapSymbol {m n : ℕ} (f : Fin m → Fin n) : Symbol α (Fin m) → Symbol α (Fin n)
  | .terminal c => .terminal c
  | .nonterminal j => .nonterminal (f j)

/-- Stable expansion-length-ordered renumbering of `G` (`main.tex:491-497, 515`). -/
@[expose] def orderByLength (G : SLP α) : SLP α where
  numRules := G.numRules
  start := G.rankKeyFin G.start
  rhs k := (G.rhs (G.invRankKey k)).map (mapSymbol G.rankKeyFin)
  rhs_ne_nil k := by
    simp [G.rhs_ne_nil]
  acyclic k j' hj' := by
    obtain ⟨s, hs, hmap⟩ := List.mem_map.mp hj'
    cases s with
    | terminal c => cases hmap
    | nonterminal j =>
      simp only [mapSymbol, Symbol.nonterminal.injEq] at hmap
      subst hmap
      set i := G.invRankKey k
      have hji : j.val < i.val := G.acyclic i j hs
      have hlen : G.expLen j ≤ G.expLen i := G.expLen_le_of_mem_rhs hs
      have hlt : G.ltKey j i := by
        unfold ltKey
        rcases Nat.eq_or_lt_of_le hlen with heq | hlt
        · exact Or.inr ⟨heq, hji⟩
        · exact Or.inl hlt
      have hlt' := G.rankKeyFin_lt_of_ltKey hlt
      rwa [G.rankKeyFin_invRankKey k] at hlt'

private theorem fin_cast_cast {m n k : ℕ} (h1 : m = n) (h2 : n = k) (x : Fin m) :
    Fin.cast h2 (Fin.cast h1 x) = Fin.cast (h1.trans h2) x :=
  Fin.ext rfl

/-- `orderByLength` preserves the number of rules. -/
@[simp] theorem orderByLength_numRules (G : SLP α) :
    G.orderByLength.numRules = G.numRules := rfl

/-- `orderByLength` maps `G.start` to `G.rankKeyFin G.start`. -/
@[simp] theorem orderByLength_start (G : SLP α) :
    G.orderByLength.start = Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin G.start) := rfl

/-- `orderByLength` renames each production right-hand side via `rankKeyFin`. -/
theorem orderByLength_rhs (G : SLP α) (k : Fin G.orderByLength.numRules) :
    G.orderByLength.rhs k =
      (G.rhs (G.invRankKey (Fin.cast G.orderByLength_numRules k))).map
        (mapSymbol (Fin.cast G.orderByLength_numRules.symm ∘ G.rankKeyFin)) := rfl

/-- Semantic preservation: non-terminal `rankKeyFin i` in `G.orderByLength` derives `G.expand i`. -/
theorem orderByLength_expand (G : SLP α) (i : Fin G.numRules) :
    G.orderByLength.expand (Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin i)) =
      G.expand i := by
  induction hn : (G.rankKeyFin i).val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hn
    rw [G.orderByLength.expand_eq_flatMap, G.expand_eq_flatMap]
    rw [orderByLength_rhs, fin_cast_cast, Fin.cast_refl, id_eq, G.invRankKey_rankKeyFin,
      List.flatMap_map]
    refine List.flatMap_congr fun s hs ↦ ?_
    cases s with
    | terminal c => rfl
    | nonterminal j =>
      simp only [Function.comp_apply, mapSymbol, expandSym_nonterminal]
      have hji : j.val < i.val := G.acyclic i j hs
      have hlen : G.expLen j ≤ G.expLen i := G.expLen_le_of_mem_rhs hs
      have hlt : G.ltKey j i := by
        unfold ltKey
        rcases Nat.eq_or_lt_of_le hlen with heq | hlt
        · exact Or.inr ⟨heq, hji⟩
        · exact Or.inl hlt
      exact ih (G.rankKeyFin j).val (G.rankKeyFin_lt_of_ltKey hlt) j rfl

/-- `orderByLength` preserves the uncompressed text `G.text` (`main.tex:491-497`). -/
theorem orderByLength_text (G : SLP α) : G.orderByLength.text = G.text :=
  G.orderByLength_expand G.start

/-- `orderByLength` preserves every rule's expansion length under `rankKeyFin`. -/
theorem orderByLength_expLen (G : SLP α) (i : Fin G.numRules) :
    G.orderByLength.expLen (Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin i)) =
      G.expLen i :=
  congrArg List.length (G.orderByLength_expand i)

/-- Expansion lengths in `G.orderByLength` are non-decreasing (`main.tex:492, 515`). -/
theorem orderByLength_monotone_expLen (G : SLP α) : Monotone G.orderByLength.expLen := by
  intro k₁ k₂ hle
  set i₁ := G.invRankKey (Fin.cast G.orderByLength_numRules k₁)
  set i₂ := G.invRankKey (Fin.cast G.orderByLength_numRules k₂)
  have heq1 : G.orderByLength.expLen k₁ = G.expLen i₁ := by
    have := G.orderByLength_expLen i₁
    rwa [G.rankKeyFin_invRankKey, fin_cast_cast, Fin.cast_refl, id_eq] at this
  have heq2 : G.orderByLength.expLen k₂ = G.expLen i₂ := by
    have := G.orderByLength_expLen i₂
    rwa [G.rankKeyFin_invRankKey, fin_cast_cast, Fin.cast_refl, id_eq] at this
  rw [heq1, heq2]
  by_contra hgt
  push Not at hgt
  have hlt : G.ltKey i₂ i₁ := Or.inl hgt
  have hlt' := G.rankKeyFin_lt_of_ltKey hlt
  rw [G.rankKeyFin_invRankKey, G.rankKeyFin_invRankKey] at hlt'
  have h12 : k₁.val ≤ k₂.val := hle
  simp only [Fin.val_cast] at hlt'
  omega

/-- Under `IsNoUselessRules`, `orderByLength` places the start rule `S` last and produces a
length-ordered SLP (`main.tex:515`). -/
theorem orderByLength_isLengthOrdered (G : SLP α) (hnu : G.IsNoUselessRules) :
    G.orderByLength.IsLengthOrdered := by
  rw [SLP.isLengthOrdered_iff]
  refine ⟨G.orderByLength_monotone_expLen, ?_⟩
  have hlast : G.start.val + 1 = G.numRules := G.start_val_eq_pred_of_noUseless hnu
  have hmax : ∀ j : Fin G.numRules, j ≠ G.start → G.ltKey j G.start := by
    intro j hj
    have hlen : G.expLen j ≤ G.expLen G.start := G.expLen_le_text_length_of_noUseless hnu j
    have hval : j.val < G.start.val := by
      have hle := G.val_le_of_reachable ((G.isNoUselessRules_iff.mp hnu) j)
      by_contra hge
      exact hj (Fin.ext (by omega))
    unfold ltKey
    rcases Nat.eq_or_lt_of_le hlen with heq | hlt
    · exact Or.inr ⟨heq, hval⟩
    · exact Or.inl hlt
  have hall : ∀ k : Fin G.numRules, k.val ≤ (G.rankKeyFin G.start).val := by
    intro k
    by_cases hk : G.invRankKey k = G.start
    · have : k = G.rankKeyFin G.start := by
        rw [← hk, G.rankKeyFin_invRankKey]
      rw [this]
    · have hlt := G.rankKeyFin_lt_of_ltKey (hmax (G.invRankKey k) hk)
      rw [G.rankKeyFin_invRankKey] at hlt
      exact Nat.le_of_lt hlt
  have hpos := G.numRules_pos
  have hge := hall ⟨G.numRules - 1, Nat.sub_lt hpos Nat.one_pos⟩
  dsimp only at hge
  have hlt := (G.rankKeyFin G.start).isLt
  change (G.rankKeyFin G.start).val + 1 = G.numRules
  omega

/-- `orderByLength` preserves grammar size (`main.tex:494`). -/
theorem orderByLength_size (G : SLP α) : G.orderByLength.size = G.size := by
  rw [SLP.size_eq_sum_rhs_length, SLP.size_eq_sum_rhs_length]
  let e : Fin G.numRules ≃ Fin G.orderByLength.numRules :=
    { toFun := Fin.cast G.orderByLength_numRules.symm ∘ G.rankKeyFin
      invFun := G.invRankKey ∘ Fin.cast G.orderByLength_numRules
      left_inv := fun i ↦ by
        simp only [Function.comp_apply, fin_cast_cast, Fin.cast_refl, id_eq]
        exact G.invRankKey_rankKeyFin i
      right_inv := fun k ↦ by
        simp only [Function.comp_apply, G.rankKeyFin_invRankKey, fin_cast_cast, Fin.cast_refl,
          id_eq] }
  symm
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  change (G.rhs i).length =
    (G.orderByLength.rhs (Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin i))).length
  rw [orderByLength_rhs, fin_cast_cast, Fin.cast_refl, id_eq, G.invRankKey_rankKeyFin,
    List.length_map]

/-- `orderByLength` preserves derivation-tree height for every non-terminal. -/
theorem orderByLength_heightOf (G : SLP α) (i : Fin G.numRules) :
    G.orderByLength.heightOf (Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin i)) =
      G.heightOf i := by
  induction hn : (G.rankKeyFin i).val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hn
    rw [G.orderByLength.heightOf_eq, G.heightOf_eq]
    congr 1
    rw [orderByLength_rhs, fin_cast_cast, Fin.cast_refl, id_eq, G.invRankKey_rankKeyFin,
      List.map_map]
    have hmap : (G.rhs i).map
        (G.orderByLength.symHeight ∘
          mapSymbol (Fin.cast G.orderByLength_numRules.symm ∘ G.rankKeyFin)) =
        (G.rhs i).map G.symHeight := by
      refine List.map_congr_left fun s hs ↦ ?_
      cases s with
      | terminal c => rfl
      | nonterminal j =>
        simp only [Function.comp_apply, mapSymbol, symHeight_nonterminal]
        have hji : j.val < i.val := G.acyclic i j hs
        have hlen : G.expLen j ≤ G.expLen i := G.expLen_le_of_mem_rhs hs
        have hlt : G.ltKey j i := by
          unfold ltKey
          rcases Nat.eq_or_lt_of_le hlen with heq | hlt
          · exact Or.inr ⟨heq, hji⟩
          · exact Or.inl hlt
        exact ih (G.rankKeyFin j).val (G.rankKeyFin_lt_of_ltKey hlt) j rfl
    rw [hmap]

/-- `orderByLength` preserves derivation-tree height `h(G)`. -/
theorem orderByLength_height (G : SLP α) : G.orderByLength.height = G.height :=
  G.orderByLength_heightOf G.start

/-- `orderByLength` preserves Chomsky normal form (`IsCNF`). -/
theorem orderByLength_isCNF (G : SLP α) (hcnf : G.IsCNF) : G.orderByLength.IsCNF := by
  rw [SLP.isCNF_iff]
  intro k
  rw [orderByLength_rhs]
  rcases (G.isCNF_iff.mp hcnf) (G.invRankKey (Fin.cast G.orderByLength_numRules k)) with
    ⟨c, hc⟩ | ⟨l, r, hlr⟩
  · exact Or.inl ⟨c, by rw [hc]; rfl⟩
  · exact Or.inr ⟨Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin l),
      Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin r),
      by rw [hlr]; rfl⟩

/-- `orderByLength` preserves RePair normal form (`IsRePair`). -/
theorem orderByLength_isRePair (G : SLP α) (hrp : G.IsRePair) : G.orderByLength.IsRePair := by
  rw [SLP.isRePair_iff]
  intro k hk
  rw [orderByLength_rhs]
  have hne : G.invRankKey (Fin.cast G.orderByLength_numRules k) ≠ G.start := by
    intro heq
    apply hk
    rw [orderByLength_start, ← heq, G.rankKeyFin_invRankKey, fin_cast_cast, Fin.cast_refl, id_eq]
  rcases (G.isRePair_iff.mp hrp) (G.invRankKey (Fin.cast G.orderByLength_numRules k)) hne with
    ⟨c, hc⟩ | ⟨l, r, hlr⟩
  · exact Or.inl ⟨c, by rw [hc]; rfl⟩
  · exact Or.inr ⟨Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin l),
      Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin r),
      by rw [hlr]; rfl⟩

/-- `orderByLength` preserves absence of unary non-terminal rules (`IsNoUnaryNonterminal`). -/
theorem orderByLength_isNoUnaryNonterminal (G : SLP α) (hnu : G.IsNoUnaryNonterminal) :
    G.orderByLength.IsNoUnaryNonterminal := by
  rw [SLP.isNoUnaryNonterminal_iff]
  intro k
  rw [orderByLength_rhs]
  rcases (G.isNoUnaryNonterminal_iff.mp hnu) (G.invRankKey (Fin.cast G.orderByLength_numRules k))
    with ⟨c, hc⟩ | hlen
  · exact Or.inl ⟨c, by rw [hc]; rfl⟩
  · exact Or.inr (by rw [List.length_map]; exact hlen)

/-- `orderByLength` preserves absence of useless rules (`IsNoUselessRules`). -/
theorem orderByLength_isNoUselessRules (G : SLP α) (hnu : G.IsNoUselessRules) :
    G.orderByLength.IsNoUselessRules := by
  rw [SLP.isNoUselessRules_iff]
  have hreach : ∀ a b : Fin G.numRules, G.Reachable a b →
      G.orderByLength.Reachable
        (Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin a))
        (Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin b)) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      change Symbol.nonterminal (Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin _)) ∈
        G.orderByLength.rhs (Fin.cast G.orderByLength_numRules.symm (G.rankKeyFin _))
      rw [orderByLength_rhs, fin_cast_cast, Fin.cast_refl, id_eq, G.invRankKey_rankKeyFin]
      exact List.mem_map.mpr ⟨.nonterminal _, hstep, rfl⟩
  intro k
  have h := hreach G.start (G.invRankKey (Fin.cast G.orderByLength_numRules k))
    ((G.isNoUselessRules_iff.mp hnu) (G.invRankKey (Fin.cast G.orderByLength_numRules k)))
  rwa [G.rankKeyFin_invRankKey, fin_cast_cast, Fin.cast_refl, id_eq] at h

end SLP

/-! ### Extended Folklore Space Formulas (c)–(d) (`main.tex:505-511`) -/

/-- Space formula (c) (`main.tex:508`): naive array-of-arrays grammar encoding of an SLP uses
`size(G) * ⌈log₂(m + σ)⌉` bits. -/
@[expose] def extendedGrammarBits (G : SLP α) (σ : ℕ) : ℕ :=
  G.size * Nat.clog 2 (G.numRules + σ)

/-- Explicit formula for `extendedGrammarBits`. -/
theorem extendedGrammarBits_eq_mul_clog (G : SLP α) (σ : ℕ) :
    extendedGrammarBits G σ = G.size * Nat.clog 2 (G.numRules + σ) := rfl

/-- Space formula (d) (`main.tex:509`): naive extended folklore stores `(|S| + m)` integers up to
`n`, using `(|S| + m) * ⌈log₂(n + 1)⌉` bits. -/
@[expose] def extendedLengthBits (G : SLP α) : ℕ :=
  ((G.rhs G.start).length + G.numRules) * Nat.clog 2 (G.text.length + 1)

/-! ### FRAS Data Structures: `B_X`, `L`, `B_S` (`main.tex:513-522`) -/

/-- Bitvector `B_X` of length `m` (`main.tex:517`): bit `i` is `true` iff `i = 0` or rule `i` is
the first rule having expansion length `G.expLen i`. -/
@[expose] def ruleLengthBits (G : SLP α) : Cslib.BitString G.numRules :=
  fun i ↦ if h : i.val = 0 then true else decide (G.expLen ⟨i.val - 1, by omega⟩ < G.expLen i)

/-- Value of `B_X` at any non-zero index `i`. -/
theorem ruleLengthBits_of_ne_zero (G : SLP α) {i : Fin G.numRules} (hi : i.val ≠ 0) :
    ruleLengthBits G i = decide (G.expLen ⟨i.val - 1, by omega⟩ < G.expLen i) := by
  simp [ruleLengthBits, hi]

/-- Sorted array `L` of unique rule string lengths (`main.tex:516`). -/
@[expose] def uniqueLengths (G : SLP α) : List ℕ :=
  (Cslib.BitString.positions (ruleLengthBits G)).map G.expLen

/-- `uniqueLengths G` maps `G.expLen` across the set-bit positions of `B_X`. -/
theorem uniqueLengths_eq_map_positions (G : SLP α) :
    uniqueLengths G = (Cslib.BitString.positions (ruleLengthBits G)).map G.expLen := rfl

/-- The number of set bits in `B_X` equals `|L|` (`main.tex:517, 531`). -/
theorem weight_ruleLengthBits (G : SLP α) :
    Cslib.BitString.weight (ruleLengthBits G) = (uniqueLengths G).length := by
  rw [uniqueLengths, List.length_map, Cslib.BitString.length_positions]

/-- `B_X[0] = true` whenever `0 < G.numRules`. -/
theorem ruleLengthBits_zero (G : SLP α) :
    ruleLengthBits G ⟨0, G.numRules_pos⟩ = true := by
  simp [ruleLengthBits]

/-- For a length-ordered SLP, `uniqueLengths G` is strictly increasing (`main.tex:516`). -/
theorem uniqueLengths_pairwise_lt (G : SLP α) (hmono : Monotone G.expLen) :
    (uniqueLengths G).Pairwise (· < ·) := by
  rw [uniqueLengths, List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.getElem_map]
  have hp := List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions (ruleLengthBits G))
  have ha' : a < (Cslib.BitString.positions (ruleLengthBits G)).length := by simpa using ha
  have hb' : b < (Cslib.BitString.positions (ruleLengthBits G)).length := by simpa using hb
  set ia := (Cslib.BitString.positions (ruleLengthBits G))[a]'ha'
  set ib := (Cslib.BitString.positions (ruleLengthBits G))[b]'hb'
  have hlt : ia.val < ib.val := hp a b ha' hb' hab
  have hbit_b : ruleLengthBits G ib = true :=
    (Cslib.BitString.mem_positions (x := ruleLengthBits G)).mp (List.getElem_mem hb')
  have hib0 : ib.val ≠ 0 := by omega
  have hstep : G.expLen ⟨ib.val - 1, by omega⟩ < G.expLen ib := by
    simp only [ruleLengthBits, hib0, ↓reduceDIte, decide_eq_true_eq] at hbit_b
    exact hbit_b
  have hle : G.expLen ia ≤ G.expLen ⟨ib.val - 1, by omega⟩ :=
    hmono (show ia ≤ ⟨ib.val - 1, by omega⟩ from by change ia.val ≤ ib.val - 1; omega)
  exact lt_of_le_of_lt hle hstep

/-- Key lookup invariant of `(B_X, L)` (`main.tex:451-452, 516-517`): for every non-terminal `j`
of a length-ordered SLP, `r = rank(B_X, j + 1)` gives `1 ≤ r ≤ |L|` and `L[r - 1] = |expand j|`. -/
theorem uniqueLengths_rank1_eq_expLen (G : SLP α) (hmono : Monotone G.expLen)
    (j : Fin G.numRules) :
    let r := rank1 (ruleLengthBits G) (j.val + 1)
    1 ≤ r ∧ r ≤ (uniqueLengths G).length ∧
      (uniqueLengths G).getD (r - 1) 0 = G.expLen j := by
  have hint := rank1_select1_interval G.numRules_pos (ruleLengthBits G)
    (ruleLengthBits_zero G) (p := j.val + 1) (by omega)
  obtain ⟨hr1, hrw, hlo, hhi⟩ := hint
  set r := rank1 (ruleLengthBits G) (j.val + 1)
  have hlen : (uniqueLengths G).length = Cslib.BitString.weight (ruleLengthBits G) :=
    (weight_ruleLengthBits G).symm
  refine ⟨hr1, hlen ▸ hrw, ?_⟩
  set s := select1Zero (ruleLengthBits G) r
  have hs_le : s ≤ j.val := by omega
  have hs_lt : s < G.numRules := select1Zero_lt (ruleLengthBits G) hr1 hrw
  -- Every index `t` with `s < t ≤ j.val` has `ruleLengthBits G t = false`
  have hfalse_between : ∀ (t : ℕ) (ht_gt : s < t) (ht_le : t ≤ j.val),
      ruleLengthBits G ⟨t, by omega⟩ = false := by
    intro t ht_gt ht_le
    cases hbt : ruleLengthBits G ⟨t, by omega⟩
    · rfl
    · exfalso
      have hmem : (⟨t, by omega⟩ : Fin G.numRules) ∈ Cslib.BitString.positions (ruleLengthBits G) :=
        (Cslib.BitString.mem_positions (x := ruleLengthBits G)).mpr hbt
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hpos_len : (Cslib.BitString.positions (ruleLengthBits G)).length =
          Cslib.BitString.weight (ruleLengthBits G) := Cslib.BitString.length_positions _
      have hp :=
        List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions (ruleLengthBits G))
      have hs_eq : s = ((Cslib.BitString.positions (ruleLengthBits G))[r - 1]'(by omega)).val :=
        select1Zero_eq_positions_getElem (ruleLengthBits G) hr1 hrw
      have hidx_gt : r - 1 < idx := by
        by_contra hle
        rcases Nat.eq_or_lt_of_le (show idx ≤ r - 1 by omega) with heq | hlt'
        · subst heq
          have : t = s := by rw [hs_eq]; exact congrArg Fin.val hget.symm
          omega
        · have hval_lt : ((Cslib.BitString.positions (ruleLengthBits G))[idx]'hidx).val < s := by
            rw [hs_eq]; exact hp idx (r - 1) hidx (by omega) hlt'
          have : ((Cslib.BitString.positions (ruleLengthBits G))[idx]'hidx).val = t :=
            congrArg Fin.val hget
          omega
      have hr_lt_w : r < Cslib.BitString.weight (ruleLengthBits G) := by omega
      have hhi' := hhi hr_lt_w
      have hsel_next : select1Zero (ruleLengthBits G) (r + 1) =
          ((Cslib.BitString.positions (ruleLengthBits G))[r]'(by omega)).val := by
        simpa [Nat.add_sub_cancel] using
          select1Zero_eq_positions_getElem (ruleLengthBits G) (r := r + 1) (by omega) (by omega)
      rw [hsel_next] at hhi'
      have hval_le : ((Cslib.BitString.positions (ruleLengthBits G))[r]'(by omega)).val ≤ t := by
        rcases Nat.eq_or_lt_of_le (show r ≤ idx by omega) with heq | hlt'
        · subst heq; exact le_of_eq (congrArg Fin.val hget)
        · have hlt_v := hp r idx (by omega) hidx hlt'
          have : ((Cslib.BitString.positions (ruleLengthBits G))[idx]'hidx).val = t :=
            congrArg Fin.val hget
          omega
      omega
  -- By induction on `d = j.val - s`, `expLen` is constant on `[s, j.val]`
  have hconst : ∀ d (hd : s + d ≤ j.val), G.expLen ⟨s + d, by omega⟩ = G.expLen ⟨s, hs_lt⟩ := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hfb := hfalse_between (s + d + 1) (by omega) (by omega)
      have hne0 : s + d + 1 ≠ 0 := by omega
      simp only [ruleLengthBits, hne0, ↓reduceDIte, decide_eq_false_iff_not, not_lt] at hfb
      have hle2 : G.expLen ⟨s + d, by omega⟩ ≤ G.expLen ⟨s + d + 1, by omega⟩ :=
        hmono (show (⟨s + d, by omega⟩ : Fin G.numRules) ≤ ⟨s + d + 1, by omega⟩ from by
          change s + d ≤ s + d + 1; omega)
      have heq_sub : (⟨s + d + 1 - 1, by omega⟩ : Fin G.numRules) = ⟨s + d, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq_sub] at hfb
      have heq : G.expLen ⟨s + d + 1, by omega⟩ = G.expLen ⟨s + d, by omega⟩ := by omega
      have hfin_add : (⟨s + (d + 1), by omega⟩ : Fin G.numRules) = ⟨s + d + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin_add, heq, ih (by omega)]
  have hexp_eq : G.expLen j = G.expLen ⟨s, hs_lt⟩ := by
    have h := hconst (j.val - s) (by omega)
    have hfin : (⟨s + (j.val - s), by omega⟩ : Fin G.numRules) = j := Fin.ext (by dsimp only; omega)
    rwa [hfin] at h
  rw [hexp_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp only [uniqueLengths, List.getElem_map, Option.getD_some]
  congr 1
  ext
  exact (select1Zero_eq_positions_getElem (ruleLengthBits G) hr1 hrw).symm

/-- Every rule expansion length appears in `uniqueLengths G` (and conversely). -/
theorem mem_uniqueLengths_iff (G : SLP α) (hmono : Monotone G.expLen) (l : ℕ) :
    l ∈ uniqueLengths G ↔ ∃ i : Fin G.numRules, G.expLen i = l := by
  constructor
  · intro hl
    rw [uniqueLengths, List.mem_map] at hl
    obtain ⟨i, -, rfl⟩ := hl
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨hr1, hrlen, hget⟩ := uniqueLengths_rank1_eq_expLen G hmono i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hget
    rw [← hget]
    exact List.getElem_mem _

/-- 0-based starting text position of the `t`-th symbol on the start rule right-hand side
`G.rhs G.start` (`main.tex:518`). -/
@[expose] def startPos (G : SLP α) (t : ℕ) : ℕ :=
  (((G.rhs G.start).take t).map G.symLen).sum

/-- `startPos G t` sums `symLen` over the first `t` symbols of `G.rhs G.start`. -/
theorem startPos_eq_sum_take (G : SLP α) (t : ℕ) :
    startPos G t = (((G.rhs G.start).take t).map G.symLen).sum := rfl

/-- `startPos G 0 = 0`. -/
@[simp] theorem startPos_zero (G : SLP α) : startPos G 0 = 0 := rfl

/-- Step recurrence for `startPos`. -/
theorem startPos_succ (G : SLP α) {t : ℕ} (ht : t < (G.rhs G.start).length) :
    startPos G (t + 1) = startPos G t + G.symLen ((G.rhs G.start)[t]'ht) := by
  unfold startPos
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]

/-- `startPos G |S| = |G.text|`. -/
theorem startPos_length (G : SLP α) :
    startPos G (G.rhs G.start).length = G.text.length := by
  rw [startPos, List.take_length, SLP.text_eq_expand_start, ← SLP.expLen_eq_length_expand,
    SLP.expLen_eq_sum_rhs]

/-- `startPos` is strictly increasing on `0..|S|`. -/
theorem startPos_strictMono (G : SLP α) {t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) (ht2 : t₂ ≤ (G.rhs G.start).length) :
    startPos G t₁ < startPos G t₂ := by
  induction t₂ with
  | zero => omega
  | succ t₂ ih =>
    rw [startPos_succ G (by omega)]
    have hpos : 0 < G.symLen ((G.rhs G.start)[t₂]'(by omega)) := G.symLen_pos _
    rcases Nat.eq_or_lt_of_le (show t₁ ≤ t₂ by omega) with rfl | hlt'
    · omega
    · have := ih hlt' (by omega)
      omega

/-- Every starting position `startPos G t` for `t < |S|` is strictly less than `|G.text|`. -/
theorem startPos_lt_text_length (G : SLP α) {t : ℕ} (ht : t < (G.rhs G.start).length) :
    startPos G t < G.text.length := by
  rw [← startPos_length G]
  exact startPos_strictMono G ht (le_refl _)

/-- Bitvector `B_S` of length `n = |G.text|` (`main.tex:518`): bit `pos` is `true` iff `pos` is
the starting text position of some symbol in the start rule `G.rhs G.start`. -/
@[expose] def startRuleBits (G : SLP α) : Cslib.BitString G.text.length :=
  fun pos ↦ decide (∃ t : Fin (G.rhs G.start).length, startPos G t.val = pos.val)

/-- `B_S[0] = true`. -/
theorem startRuleBits_zero (G : SLP α) :
    startRuleBits G ⟨0, G.text_length_pos⟩ = true := by
  have hne : 0 < (G.rhs G.start).length := List.length_pos_of_ne_nil (G.rhs_ne_nil G.start)
  simp only [startRuleBits, decide_eq_true_eq]
  exact ⟨⟨0, hne⟩, rfl⟩

/-- The `1`-bit positions of `B_S` are precisely `[startPos G 0, ..., startPos G (|S| - 1)]`. -/
theorem positions_startRuleBits (G : SLP α) :
    Cslib.BitString.positions (startRuleBits G) =
      (List.finRange (G.rhs G.start).length).map fun t ↦
        ⟨startPos G t.val, startPos_lt_text_length G t.isLt⟩ := by
  have h1 : (Cslib.BitString.positions (startRuleBits G)).Pairwise (· < ·) :=
    Cslib.BitString.pairwise_positions _
  have hf_mono : StrictMono fun t : Fin (G.rhs G.start).length ↦
      (⟨startPos G t.val, startPos_lt_text_length G t.isLt⟩ : Fin G.text.length) := by
    intro t₁ t₂ hlt
    exact startPos_strictMono G hlt (Nat.le_of_lt t₂.isLt)
  have h2 : ((List.finRange (G.rhs G.start).length).map fun t ↦
      (⟨startPos G t.val, startPos_lt_text_length G t.isLt⟩ : Fin G.text.length)).Pairwise
      (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_finRange]
    exact hf_mono hij
  have hperm : (Cslib.BitString.positions (startRuleBits G)).Perm
      ((List.finRange (G.rhs G.start).length).map fun t ↦
        ⟨startPos G t.val, startPos_lt_text_length G t.isLt⟩) := by
    refine (List.perm_ext_iff_of_nodup (Cslib.BitString.nodup_positions _)
      ((List.nodup_finRange _).map hf_mono.injective)).mpr fun pos ↦ ?_
    rw [Cslib.BitString.mem_positions]
    simp only [startRuleBits, decide_eq_true_eq, List.mem_map, List.mem_finRange, true_and,
      Fin.ext_iff]
  exact hperm.eq_of_pairwise (fun _ _ _ _ hlt1 hlt2 ↦ absurd (lt_trans hlt1 hlt2) (lt_irrefl _))
    h1 h2

/-- The number of set bits in `B_S` equals `|S| = (G.rhs G.start).length` (`main.tex:518, 531`). -/
theorem weight_startRuleBits (G : SLP α) :
    Cslib.BitString.weight (startRuleBits G) = (G.rhs G.start).length := by
  rw [← Cslib.BitString.length_positions, positions_startRuleBits, List.length_map,
    List.length_finRange]

/-- For `1 ≤ r ≤ |S|`, `select1Zero (startRuleBits G) r = startPos G (r - 1)`. -/
theorem select1Zero_startRuleBits (G : SLP α) {r : ℕ}
    (hr1 : 1 ≤ r) (hrS : r ≤ (G.rhs G.start).length) :
    select1Zero (startRuleBits G) r = startPos G (r - 1) := by
  have hrw : r ≤ Cslib.BitString.weight (startRuleBits G) := by
    rw [weight_startRuleBits]; exact hrS
  rw [select1Zero_eq_positions_getElem (startRuleBits G) hr1 hrw]
  simp only [positions_startRuleBits, List.getElem_map, List.getElem_finRange, Fin.val_cast]

/-- Text decomposition at the start rule: `G.text` splits into prefix of length `startPos G t`,
the `t`-th child expansion, and the remaining suffix. -/
theorem text_getElem_eq_expandSym_start (G : SLP α) {t p : ℕ}
    (ht : t < (G.rhs G.start).length)
    (hlo : startPos G t < p)
    (hhi : p ≤ startPos G (t + 1)) :
    G.text[p - 1]'(by
      have := startPos_length G
      have hle : startPos G (t + 1) ≤ startPos G (G.rhs G.start).length := by
        rcases Nat.eq_or_lt_of_le (show t + 1 ≤ (G.rhs G.start).length by omega) with heq | hlt
        · rw [heq]
        · exact Nat.le_of_lt (startPos_strictMono G hlt (le_refl _))
      omega) =
    (G.expandSym ((G.rhs G.start)[t]'ht))[p - 1 - startPos G t]'(by
      rw [startPos_succ G ht] at hhi
      change p - 1 - startPos G t < G.symLen ((G.rhs G.start)[t]'ht)
      omega) := by
  have hsplit : G.rhs G.start =
      (G.rhs G.start).take t ++ [(G.rhs G.start)[t]'ht] ++ (G.rhs G.start).drop (t + 1) := by
    rw [← List.take_succ_eq_append_getElem ht, List.take_append_drop]
  have htext : G.text =
      ((G.rhs G.start).take t).flatMap G.expandSym ++
      G.expandSym ((G.rhs G.start)[t]'ht) ++
      ((G.rhs G.start).drop (t + 1)).flatMap G.expandSym := by
    rw [SLP.text_eq_expand_start, G.expand_eq_flatMap]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hpref_len : (((G.rhs G.start).take t).flatMap G.expandSym).length = startPos G t := by
    rw [List.length_flatMap, startPos]; rfl
  have hchild_len : (G.expandSym ((G.rhs G.start)[t]'ht)).length =
      G.symLen ((G.rhs G.start)[t]'ht) := rfl
  rw [startPos_succ G ht] at hhi
  have hlt_ab : p - 1 < (((G.rhs G.start).take t).flatMap G.expandSym ++
      G.expandSym ((G.rhs G.start)[t]'ht)).length := by
    rw [List.length_append, hpref_len, hchild_len]
    omega
  simp only [htext, List.getElem_append_left hlt_ab,
    List.getElem_append_right (show (((G.rhs G.start).take t).flatMap G.expandSym).length ≤ p - 1 by
      rw [hpref_len]; omega)]
  congr 1
  omega

/-- Bundled FRAS index data structures `(L, B_X, B_S)` and their Elias–Fano sparse bitvectors for
an SLP `G` (`main.tex:513-522, 528-531`). -/
structure FRASIndex (G : SLP α) where
  /-- Sorted array `L` of unique rule string lengths (`main.tex:516`). -/
  uniqueLen : List ℕ
  /-- Length-`m` bitvector `B_X` marking the first rule of each length (`main.tex:517`). -/
  bx : Cslib.BitString G.numRules
  /-- Length-`n` bitvector `B_S` marking start-rule symbol text positions (`main.tex:518`). -/
  bs : Cslib.BitString G.text.length
  /-- Elias–Fano sparse bitvector encoding of `B_X` (`main.tex:528-529`). -/
  sparseBX : SparseBitVector
  /-- Elias–Fano sparse bitvector encoding of `B_S` (`main.tex:528-529`). -/
  sparseBS : SparseBitVector

/-- Build the FRAS index from an ordered SLP `G`. -/
def FRASIndex.build (G : SLP α) : FRASIndex G where
  uniqueLen := uniqueLengths G
  bx := ruleLengthBits G
  bs := startRuleBits G
  sparseBX := SparseBitVector.ofBitString (ruleLengthBits G)
  sparseBS := SparseBitVector.ofBitString (startRuleBits G)

/-- `uniqueLen` field of `FRASIndex.build G`. -/
@[simp] theorem FRASIndex.build_uniqueLen (G : SLP α) :
    (FRASIndex.build G).uniqueLen = uniqueLengths G := by rfl

/-- `bx` field of `FRASIndex.build G`. -/
@[simp] theorem FRASIndex.build_bx (G : SLP α) :
    (FRASIndex.build G).bx = ruleLengthBits G := by rfl

/-- `bs` field of `FRASIndex.build G`. -/
@[simp] theorem FRASIndex.build_bs (G : SLP α) :
    (FRASIndex.build G).bs = startRuleBits G := by rfl

/-- `sparseBX` field of `FRASIndex.build G`. -/
@[simp] theorem FRASIndex.build_sparseBX (G : SLP α) :
    (FRASIndex.build G).sparseBX = SparseBitVector.ofBitString (ruleLengthBits G) := by rfl

/-- `sparseBS` field of `FRASIndex.build G`. -/
@[simp] theorem FRASIndex.build_sparseBS (G : SLP α) :
    (FRASIndex.build G).sparseBS = SparseBitVector.ofBitString (startRuleBits G) := by rfl

/-! ### Algorithm 2: Modified Folklore Random Access (`main.tex:434-465`) -/

/-- Inner `for` loop of Algorithm 2 (`main.tex:450-459`): scans symbols `X_j` in `syms`, looking
up each symbol's length via `lenOfSym`, returning `(chosenSymbol, updatedOffset, iters)`. -/
def scanRhs {m : ℕ} (lenOfSym : Symbol α (Fin m) → ℕ) :
    List (Symbol α (Fin m)) → ℕ → Option (Symbol α (Fin m)) × ℕ × ℕ
  | [], p => (none, p, 0)
  | s :: rest, p =>
    let len := lenOfSym s
    if p ≤ len then (some s, p, 1)
    else
      let res := scanRhs lenOfSym rest (p - len)
      (res.1, res.2.1, res.2.2 + 1)

/-- `scanRhs` on an empty symbol list. -/
@[simp] theorem scanRhs_nil {m : ℕ} (lenOfSym : Symbol α (Fin m) → ℕ) (p : ℕ) :
    scanRhs lenOfSym [] p = (none, p, 0) := by rfl

/-- `scanRhs` on a non-empty symbol list `s :: rest`. -/
theorem scanRhs_cons {m : ℕ} (lenOfSym : Symbol α (Fin m) → ℕ)
    (s : Symbol α (Fin m)) (rest : List (Symbol α (Fin m))) (p : ℕ) :
    scanRhs lenOfSym (s :: rest) p =
      let len := lenOfSym s
      if p ≤ len then (some s, p, 1)
      else
        let res := scanRhs lenOfSym rest (p - len)
        (res.1, res.2.1, res.2.2 + 1) := by rfl

/-- Correctness and step count of `scanRhs` on any non-empty symbol list when
`lenOfSym = G.symLen`. -/
theorem scanRhs_spec (G : SLP α) (syms : List (Symbol α (Fin G.numRules))) (p : ℕ)
    (hp1 : 1 ≤ p) (hplen : p ≤ (syms.map G.symLen).sum) :
    let res := scanRhs G.symLen syms p
    ∃ (s : Symbol α (Fin G.numRules)) (p' iters : ℕ),
      res = (some s, p', iters) ∧
      s ∈ syms ∧
      1 ≤ p' ∧ p' ≤ G.symLen s ∧ p' ≤ p ∧
      1 ≤ iters ∧ iters ≤ syms.length ∧
      iters ≤ (p - p') + 1 ∧
      (syms.flatMap G.expandSym)[p - 1]? = (G.expandSym s)[p' - 1]? := by
  induction syms generalizing p with
  | nil =>
    simp at hplen
    omega
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons] at hplen
    rw [scanRhs]
    by_cases hple : p ≤ G.symLen s
    · simp only [hple, ↓reduceIte]
      refine ⟨s, p, 1, rfl, List.mem_cons_self, hp1, hple, le_refl p, le_refl 1, by simp,
        by omega, ?_⟩
      simp only [List.flatMap_cons]
      have hlt : p - 1 < (G.expandSym s).length := by change p - 1 < G.symLen s; omega
      exact List.getElem?_append_left hlt
    · simp only [hple, ↓reduceIte]
      have hspos : 0 < G.symLen s := G.symLen_pos s
      obtain ⟨t, p', iters, hres, hmem, hp'1, hp'le, hp'p, hit1, hitle, hitp, hchar⟩ :=
        ih (p - G.symLen s) (by omega) (by omega)
      rw [hres]
      refine ⟨t, p', iters + 1, rfl, List.mem_cons_of_mem _ hmem, hp'1, hp'le, by omega, by omega,
        by simp; omega, by omega, ?_⟩
      simp only [List.flatMap_cons]
      have hge : (G.expandSym s).length ≤ p - 1 := by change G.symLen s ≤ p - 1; omega
      rw [List.getElem?_append_right hge]
      have hsub : p - 1 - (G.expandSym s).length = p - G.symLen s - 1 := by
        change p - 1 - G.symLen s = p - G.symLen s - 1; omega
      rw [hsub]
      exact hchar

/-- Outer `while` loop of Algorithm 2 (`main.tex:449-462`), descending from a current symbol `sym`
using `lenOfSym`, returning `(outputChar, visitedNonterminals, totalForIters)`. -/
def modifiedFolkloreDescend (G : SLP α) (lenOfSym : Symbol α (Fin G.numRules) → ℕ)
    (sym : Symbol α (Fin G.numRules)) (p : ℕ) : Option α × List (Fin G.numRules) × ℕ :=
  match sym with
  | .terminal c => (some c, [], 0)
  | .nonterminal i =>
    let scan := scanRhs lenOfSym (G.rhs i) p
    match scan.1 with
    | none => (none, [i], scan.2.2)
    | some nextSym =>
      match nextSym with
      | .terminal c => (some c, [i], scan.2.2)
      | .nonterminal j =>
        if _ : j.val < i.val then
          let sub := modifiedFolkloreDescend G lenOfSym (.nonterminal j) scan.2.1
          (sub.1, i :: sub.2.1, scan.2.2 + sub.2.2)
        else (none, [i], scan.2.2)
termination_by match sym with | .terminal _ => 0 | .nonterminal i => i.val + 1

/-- `modifiedFolkloreDescend` at a terminal symbol. -/
@[simp] theorem modifiedFolkloreDescend_terminal (G : SLP α)
    (lenOfSym : Symbol α (Fin G.numRules) → ℕ) (c : α) (p : ℕ) :
    modifiedFolkloreDescend G lenOfSym (.terminal c) p = (some c, [], 0) := by
  rw [modifiedFolkloreDescend]

/-- `modifiedFolkloreDescend` at a non-terminal symbol `i`. -/
theorem modifiedFolkloreDescend_nonterminal (G : SLP α)
    (lenOfSym : Symbol α (Fin G.numRules) → ℕ) (i : Fin G.numRules) (p : ℕ) :
    modifiedFolkloreDescend G lenOfSym (.nonterminal i) p =
      let scan := scanRhs lenOfSym (G.rhs i) p
      match scan.1 with
      | none => (none, [i], scan.2.2)
      | some nextSym =>
        match nextSym with
        | .terminal c => (some c, [i], scan.2.2)
        | .nonterminal j =>
          if _ : j.val < i.val then
            let sub := modifiedFolkloreDescend G lenOfSym (.nonterminal j) scan.2.1
            (sub.1, i :: sub.2.1, scan.2.2 + sub.2.2)
          else (none, [i], scan.2.2) := by
  rw [modifiedFolkloreDescend]
  rfl

/-- Symbol length lookup via `(B_X, L)` (`main.tex:451-452`): returns `1` for raw terminals and
`L[rank(B_X, j + 1) - 1]` for non-terminals `X_j`. -/
@[expose] def frasSymLen {m : ℕ} (L : List ℕ) (rankX : ℕ → ℕ) :
    Symbol α (Fin m) → ℕ
  | .terminal _ => 1
  | .nonterminal j => L.getD (rankX (j.val + 1) - 1) 0

/-- For a length-ordered SLP, `frasSymLen` using `rank1 (ruleLengthBits G)` equals `G.symLen`. -/
theorem frasSymLen_eq_symLen (G : SLP α) (hmono : Monotone G.expLen) :
    frasSymLen (uniqueLengths G) (rank1 (ruleLengthBits G)) = G.symLen := by
  funext s
  cases s with
  | terminal c => rfl
  | nonterminal j =>
    exact (uniqueLengths_rank1_eq_expLen G hmono j).2.2

/-- For a length-ordered SLP, `frasSymLen` using Elias–Fano `efRank` also equals `G.symLen`. -/
theorem frasSymLen_sparse_eq_symLen (G : SLP α) (hmono : Monotone G.expLen) :
    frasSymLen (uniqueLengths G) ((SparseBitVector.ofBitString (ruleLengthBits G)).efRank) =
      G.symLen := by
  have hfn : (SparseBitVector.ofBitString (ruleLengthBits G)).efRank = rank1 (ruleLengthBits G) :=
    funext (SparseBitVector.efRank_eq_rank1 (ruleLengthBits G))
  rw [hfn]
  exact frasSymLen_eq_symLen G hmono

/-- Generic Algorithm 2 trace (`main.tex:434-465`, with 1-based offset repair
`p' = p - select1Zero B_S r = p - select1 B_S r + 1`), parameterized by bitvector `rank`/`select`
operations. Returns `(outputChar, visitedNonterminalsIncludingStart, totalForLoopIters)`. -/
@[expose] def modifiedFolkloreTraceWith (G : SLP α) (L : List ℕ)
    (rankS selectZeroS rankX : ℕ → ℕ) (p : ℕ) : Option α × List (Fin G.numRules) × ℕ :=
  let r := rankS p
  match (G.rhs G.start)[r - 1]? with
  | none => (none, [G.start], 0)
  | some sym =>
    let p' := p - selectZeroS r
    let res := modifiedFolkloreDescend G (frasSymLen L rankX) sym p'
    (res.1, G.start :: res.2.1, res.2.2)

/-- Algorithm 2 trace using dense bitvectors `B_S`, `B_X`. -/
@[expose] def modifiedFolkloreTrace (G : SLP α) (p : ℕ) : Option α × List (Fin G.numRules) × ℕ :=
  let idx := FRASIndex.build G
  modifiedFolkloreTraceWith G idx.uniqueLen (rank1 idx.bs) (select1Zero idx.bs) (rank1 idx.bx) p

/-- Algorithm 2 trace using Elias–Fano sparse bitvectors (`main.tex:528-531`). -/
@[expose] def modifiedFolkloreSparseTrace (G : SLP α) (p : ℕ) :
    Option α × List (Fin G.numRules) × ℕ :=
  let idx := FRASIndex.build G
  modifiedFolkloreTraceWith G idx.uniqueLen idx.sparseBS.efRank idx.sparseBS.efSelectZero
    idx.sparseBX.efRank p

/-- The dense and Elias–Fano sparse instantiations of Algorithm 2 produce identical traces. -/
theorem modifiedFolkloreSparseTrace_eq (G : SLP α) (p : ℕ) :
    modifiedFolkloreSparseTrace G p = modifiedFolkloreTrace G p := by
  unfold modifiedFolkloreSparseTrace modifiedFolkloreTrace FRASIndex.build
  dsimp only
  have h1 : (SparseBitVector.ofBitString (startRuleBits G)).efRank = rank1 (startRuleBits G) :=
    funext (SparseBitVector.efRank_eq_rank1 _)
  have h2 : (SparseBitVector.ofBitString (startRuleBits G)).efSelectZero =
      select1Zero (startRuleBits G) :=
    funext (SparseBitVector.efSelectZero_eq_select1Zero _)
  have h3 : (SparseBitVector.ofBitString (ruleLengthBits G)).efRank = rank1 (ruleLengthBits G) :=
    funext (SparseBitVector.efRank_eq_rank1 _)
  rw [h1, h2, h3]

/-- Character returned by Algorithm 2 (dense bitvectors). -/
@[expose] def modifiedFolkloreAccess (G : SLP α) (p : ℕ) : Option α :=
  (modifiedFolkloreTrace G p).1

/-- Character returned by Algorithm 2 (Elias–Fano sparse bitvectors). -/
@[expose] def modifiedFolkloreSparseAccess (G : SLP α) (p : ℕ) : Option α :=
  (modifiedFolkloreSparseTrace G p).1

/-- Visited non-terminals path of Algorithm 2. -/
@[expose] def modifiedFolklorePath (G : SLP α) (p : ℕ) : List (Fin G.numRules) :=
  (modifiedFolkloreTrace G p).2.1

/-- Total inner `for`-loop iterations (= number of `rank(B_X, ·)` queries) of Algorithm 2. -/
@[expose] def modifiedFolkloreForSteps (G : SLP α) (p : ℕ) : ℕ :=
  (modifiedFolkloreTrace G p).2.2

/-- Semantic decomposition of Algorithm 2 on any length-ordered SLP `G` and valid position
`1 ≤ p ≤ |G.text|`: locates the unique child index `r = rank1 B_S p` (`1 ≤ r ≤ |S|`) with
`startPos G (r - 1) < p ≤ startPos G r` and reduces `modifiedFolklorePath` and
`modifiedFolkloreForSteps` to `modifiedFolkloreDescend`. -/
theorem modifiedFolkloreTrace_spec (G : SLP α) (hmono : Monotone G.expLen) {p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    let r := rank1 (startRuleBits G) p
    ∃ (hr1 : 1 ≤ r) (hrS : r ≤ (G.rhs G.start).length),
      startPos G (r - 1) < p ∧
      p ≤ startPos G r ∧
      let sym := (G.rhs G.start)[r - 1]'(by omega)
      let desc := modifiedFolkloreDescend G G.symLen sym (p - startPos G (r - 1))
      modifiedFolkloreAccess G p = desc.1 ∧
      modifiedFolklorePath G p = G.start :: desc.2.1 ∧
      modifiedFolkloreForSteps G p = desc.2.2 := by
  have hint := rank1_select1_interval G.text_length_pos (startRuleBits G)
    (startRuleBits_zero G) hp1
  obtain ⟨hr1, hrw, hlo, hhi⟩ := hint
  set r := rank1 (startRuleBits G) p
  have hrS : r ≤ (G.rhs G.start).length := by rwa [weight_startRuleBits] at hrw
  have hsel : select1Zero (startRuleBits G) r = startPos G (r - 1) :=
    select1Zero_startRuleBits G hr1 hrS
  rw [hsel] at hlo
  have hhi_next : p ≤ startPos G r := by
    by_cases hlt : r < (G.rhs G.start).length
    · have hltw : r < Cslib.BitString.weight (startRuleBits G) := by
        rw [weight_startRuleBits]; exact hlt
      have := hhi hltw
      rwa [select1Zero_startRuleBits G (by omega) (by omega), Nat.add_sub_cancel] at this
    · have hreq : r = (G.rhs G.start).length := by omega
      rw [hreq, startPos_length]; exact hpn
  have htr : modifiedFolkloreTrace G p =
      let desc := modifiedFolkloreDescend G G.symLen ((G.rhs G.start)[r - 1]'(by omega))
        (p - startPos G (r - 1))
      (desc.1, G.start :: desc.2.1, desc.2.2) := by
    unfold modifiedFolkloreTrace modifiedFolkloreTraceWith
    simp only [FRASIndex.build_uniqueLen, FRASIndex.build_bx, FRASIndex.build_bs]
    rw [frasSymLen_eq_symLen G hmono, hsel, List.getElem?_eq_getElem (by omega)]
  refine ⟨hr1, hrS, hlo, hhi_next, ?_, ?_, ?_⟩
  · rw [modifiedFolkloreAccess, htr]
  · rw [modifiedFolklorePath, htr]
  · rw [modifiedFolkloreForSteps, htr]

/-- Sparse-bitvector characterization of `modifiedFolkloreForSteps G p`. -/
theorem modifiedFolkloreForSteps_eq_sparse (G : SLP α) (p : ℕ) :
    let idx := FRASIndex.build G
    let r := idx.sparseBS.efRank p
    modifiedFolkloreForSteps G p =
      match (G.rhs G.start)[r - 1]? with
      | none => 0
      | some sym =>
        (modifiedFolkloreDescend G (frasSymLen idx.uniqueLen idx.sparseBX.efRank) sym
          (p - idx.sparseBS.efSelectZero r)).2.2 := by
  unfold modifiedFolkloreForSteps
  rw [← modifiedFolkloreSparseTrace_eq]
  unfold modifiedFolkloreSparseTrace modifiedFolkloreTraceWith
  dsimp only
  cases (G.rhs G.start)[(FRASIndex.build G).sparseBS.efRank p - 1]? <;> rfl

/-- Correctness of `modifiedFolkloreDescend` when `lenOfSym = G.symLen`. -/
theorem modifiedFolkloreDescend_eq (G : SLP α) (sym : Symbol α (Fin G.numRules)) {p : ℕ}
    (hp1 : 1 ≤ p) (hplen : p ≤ G.symLen sym) :
    (modifiedFolkloreDescend G G.symLen sym p).1 =
      some ((G.expandSym sym)[p - 1]'(by change p - 1 < G.symLen sym; omega)) := by
  cases sym with
  | terminal c =>
    rw [modifiedFolkloreDescend]
    have hlen1 : G.symLen (.terminal c) = 1 := rfl
    have hpeq : p = 1 := by omega
    subst hpeq
    rfl
  | nonterminal i =>
    induction hn : i.val using Nat.strong_induction_on generalizing i p with
    | _ n ih =>
      subst hn
      rw [modifiedFolkloreDescend]
      have hplen_sum : p ≤ ((G.rhs i).map G.symLen).sum := by
        rw [← G.expLen_eq_sum_rhs]; exact hplen
      obtain ⟨s, p', iters, hscan, hmem, hp'1, hp'le, _, _, _, _, hchar⟩ :=
        scanRhs_spec G (G.rhs i) p hp1 hplen_sum
      simp only [hscan]
      have hp_lt : p - 1 < ((G.rhs i).flatMap G.expandSym).length := by
        rw [← G.expand_eq_flatMap]
        change p - 1 < G.expLen i
        exact Nat.lt_of_lt_of_le (by omega) hplen
      have hp'_lt : p' - 1 < (G.expandSym s).length := by
        change p' - 1 < G.symLen s
        omega
      have hchar_eq : ((G.rhs i).flatMap G.expandSym)[p - 1]'hp_lt =
          (G.expandSym s)[p' - 1]'hp'_lt := by
        rw [List.getElem?_eq_getElem hp_lt, List.getElem?_eq_getElem hp'_lt] at hchar
        exact Option.some.inj hchar
      cases s with
      | terminal c =>
        simp only [SLP.expandSym_nonterminal, G.expand_eq_flatMap]
        rw [hchar_eq]
        have hlen1 : G.symLen (.terminal c) = 1 := rfl
        have hp'eq : p' = 1 := by omega
        subst hp'eq
        rfl
      | nonterminal j =>
        have hlt : j.val < i.val := G.acyclic i j hmem
        simp only [hlt, ↓reduceDIte]
        rw [ih j.val hlt hp'1 j hp'le rfl]
        congr 1
        conv_rhs => simp only [SLP.expandSym_nonterminal, G.expand_eq_flatMap]
        exact hchar_eq.symm

/-- Exact correctness of Algorithm 2 (`main.tex:434-465`): for every length-ordered SLP `G` and
every 1-based position `1 ≤ p ≤ |G.text|`, `modifiedFolkloreAccess G p = some T[p - 1]`. -/
theorem modifiedFolkloreAccess_eq (G : SLP α) (hmono : Monotone G.expLen) {p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    modifiedFolkloreAccess G p = some (G.text[p - 1]'(by omega)) := by
  obtain ⟨hr1, hrS, hlo, hhi_next, hacc, -, -⟩ := modifiedFolkloreTrace_spec G hmono hp1 hpn
  set r := rank1 (startRuleBits G) p
  have hhi_succ : p ≤ startPos G (r - 1 + 1) := by
    have : r - 1 + 1 = r := by omega
    rwa [this]
  have hp'_le : p - startPos G (r - 1) ≤ G.symLen ((G.rhs G.start)[r - 1]'(by omega)) := by
    rw [startPos_succ G (by omega)] at hhi_succ; omega
  rw [hacc, modifiedFolkloreDescend_eq G _ (by omega) hp'_le]
  congr 1
  rw [text_getElem_eq_expandSym_start G (t := r - 1) (by omega) hlo hhi_succ]
  congr 1
  omega

/-- Exact correctness of Algorithm 2 with Elias–Fano sparse bitvectors (`main.tex:528-531`). -/
theorem modifiedFolkloreSparseAccess_eq (G : SLP α) (hmono : Monotone G.expLen) {p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    modifiedFolkloreSparseAccess G p = some (G.text[p - 1]'(by omega)) := by
  unfold modifiedFolkloreSparseAccess
  rw [modifiedFolkloreSparseTrace_eq]
  exact modifiedFolkloreAccess_eq G hmono hp1 hpn

/-- End-to-end FRAS random access on any (possibly unsorted) SLP `G`: preprocesses by sorting and
renumbering rules via `orderByLength`, builds Elias–Fano sparse bitvectors, and runs Algorithm 2
(`main.tex:491-497, 515-531`). -/
@[expose] def frasAccess (G : SLP α) (p : ℕ) : Option α :=
  modifiedFolkloreSparseAccess G.orderByLength p

/-- End-to-end correctness of FRAS on every SLP `G` and every `1 ≤ p ≤ |G.text|`. -/
theorem frasAccess_eq (G : SLP α) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    frasAccess G p = some (G.text[p - 1]'(by omega)) := by
  have hord := G.orderByLength_monotone_expLen
  have htext := G.orderByLength_text
  have h := modifiedFolkloreSparseAccess_eq G.orderByLength hord hp1 (by rw [htext]; exact hpn)
  rw [frasAccess, h]
  congr 1
  simp [htext]

/-! ### Substring Random Access via Derivation-Tree Traversal (`main.tex:149-151`) -/

/-- Extract `len` characters starting at 1-based offset `p` within a list of symbols by locating
the first overlapping symbol and traversing rightwards across siblings (`main.tex:151`). -/
def extractFromSyms (G : SLP α) (lenOfSym : Symbol α (Fin G.numRules) → ℕ)
    (extractSym : Symbol α (Fin G.numRules) → ℕ → ℕ → List α) :
    List (Symbol α (Fin G.numRules)) → ℕ → ℕ → List α
  | [], _, _ => []
  | _, _, 0 => []
  | s :: rest, p, len + 1 =>
    let slen := lenOfSym s
    if p > slen then
      extractFromSyms G lenOfSym extractSym rest (p - slen) (len + 1)
    else
      let avail := slen + 1 - p
      let takeHere := min (len + 1) avail
      extractSym s p takeHere ++ extractFromSyms G lenOfSym extractSym rest 1 (len + 1 - takeHere)

/-- Extract `len` characters starting at 1-based offset `p` within symbol `sym` by descending once
to `p` and traversing the derivation tree (`main.tex:149-151`). -/
def extractFromSym (G : SLP α) (lenOfSym : Symbol α (Fin G.numRules) → ℕ)
    (sym : Symbol α (Fin G.numRules)) (p len : ℕ) : List α :=
  if len = 0 then []
  else match sym with
    | .terminal c => if p = 1 then [c] else []
    | .nonterminal i =>
      extractFromSyms G lenOfSym
        (fun s p' l' ↦
          match s with
          | .terminal c => if l' = 0 then [] else if p' = 1 then [c] else []
          | .nonterminal j =>
            if _ : j.val < i.val then extractFromSym G lenOfSym (.nonterminal j) p' l'
            else [])
        (G.rhs i) p len
termination_by match sym with | .terminal _ => 0 | .nonterminal i => i.val + 1

private theorem extractFromSyms_eq (G : SLP α)
    (extractSym : Symbol α (Fin G.numRules) → ℕ → ℕ → List α)
    (syms : List (Symbol α (Fin G.numRules)))
    (hex : ∀ s ∈ syms, ∀ p len, 1 ≤ p → p ≤ G.symLen s →
      extractSym s p len = ((G.expandSym s).drop (p - 1)).take len)
    (p len : ℕ) (hp1 : 1 ≤ p) :
    extractFromSyms G G.symLen extractSym syms p len =
      ((syms.flatMap G.expandSym).drop (p - 1)).take len := by
  induction syms generalizing p len with
  | nil =>
    cases len <;> simp [extractFromSyms]
  | cons s rest ih =>
    cases len with
    | zero => simp [extractFromSyms]
    | succ len =>
      rw [extractFromSyms]
      simp only [List.flatMap_cons]
      have hlen_s : (G.expandSym s).length = G.symLen s := rfl
      by_cases hgt : p > G.symLen s
      · simp only [hgt, ↓reduceIte]
        rw [ih (fun t ht ↦ hex t (List.mem_cons_of_mem _ ht)) (p - G.symLen s) (len + 1) (by omega)]
        conv_rhs =>
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlen_s]; omega), List.nil_append,
            hlen_s]
        congr 2
        omega
      · simp only [hgt, ↓reduceIte]
        have hple : p ≤ G.symLen s := by omega
        have h1 := hex s List.mem_cons_self p (min (len + 1) (G.symLen s + 1 - p)) hp1 hple
        have h2 := ih (fun t ht ↦ hex t (List.mem_cons_of_mem _ ht)) 1
          (len + 1 - min (len + 1) (G.symLen s + 1 - p)) (le_refl 1)
        rw [h1, h2]
        simp only [Nat.sub_self, List.drop_zero]
        rw [List.drop_append, List.take_append]
        have hdrop_len : ((G.expandSym s).drop (p - 1)).length = G.symLen s + 1 - p := by
          rw [List.length_drop, hlen_s]; omega
        have hsub0 : p - 1 - (G.expandSym s).length = 0 := by rw [hlen_s]; omega
        rw [hsub0, List.drop_zero, hdrop_len]
        congr 1
        · by_cases hmin : len + 1 ≤ G.symLen s + 1 - p
          · rw [min_eq_left hmin]
          · rw [min_eq_right (by omega), List.take_of_length_le (by omega),
              List.take_of_length_le (by omega)]
        · congr 1
          omega

/-- Correctness of `extractFromSym`: recovers `((G.expandSym sym).drop (p - 1)).take len`. -/
theorem extractFromSym_eq (G : SLP α) (sym : Symbol α (Fin G.numRules)) {p len : ℕ}
    (hp1 : 1 ≤ p) (hplen : p ≤ G.symLen sym) :
    extractFromSym G G.symLen sym p len = ((G.expandSym sym).drop (p - 1)).take len := by
  cases sym with
  | terminal c =>
    rw [extractFromSym]
    have hpeq : p = 1 := by change p ≤ 1 at hplen; omega
    subst hpeq
    cases len <;> simp
  | nonterminal i =>
    induction hn : i.val using Nat.strong_induction_on generalizing i p len with
    | _ n ih =>
      subst hn
      rw [extractFromSym]
      split_ifs with hlen0
      · subst hlen0; simp
      · simp only [SLP.expandSym_nonterminal, G.expand_eq_flatMap]
        refine extractFromSyms_eq G _ (G.rhs i) ?_ p len hp1
        intro s hs p' l' hp'1 hp'le
        cases s with
        | terminal c =>
          have hp'eq : p' = 1 := by change p' ≤ 1 at hp'le; omega
          subst hp'eq
          cases l' <;> simp
        | nonterminal j =>
          have hlt : j.val < i.val := G.acyclic i j hs
          simp only [hlt, ↓reduceDIte]
          exact ih j.val hlt hp'1 j hp'le rfl

/-- FRAS substring query `T[p..q]` (`main.tex:149-151`): uses a single `rank`/`select` on
`sparseBS` to jump to the start-rule child containing `p`, then traverses the derivation tree
rightwards to emit `q + 1 - p` characters. -/
def frasSubstringAccess (G : SLP α) (p q : ℕ) : List α :=
  if p = 0 ∨ q < p ∨ G.text.length < p then []
  else
    let G' := G.orderByLength
    let idx := FRASIndex.build G'
    let r := idx.sparseBS.efRank p
    let p' := p - idx.sparseBS.efSelectZero r
    let len := q + 1 - p
    let lenFn := frasSymLen idx.uniqueLen idx.sparseBX.efRank
    extractFromSyms G' lenFn (extractFromSym G' lenFn) ((G'.rhs G'.start).drop (r - 1)) p' len

/-- Exact correctness of FRAS substring extraction: for `1 ≤ p ≤ q ≤ |G.text|` (and also `p > q`),
`frasSubstringAccess G p q = substring1 G.text p q` (`main.tex:149-151`). -/
theorem frasSubstringAccess_eq (G : SLP α) {p q : ℕ} (hqn : q ≤ G.text.length) :
    frasSubstringAccess G p q = substring1 G.text p q := by
  unfold frasSubstringAccess
  by_cases h0 : p = 0 ∨ q < p
  · rcases h0 with rfl | hlt
    · simp
    · simp [hlt]
  · push Not at h0
    obtain ⟨hp0, hpq⟩ := h0
    have hp1 : 1 ≤ p := by omega
    have hpn : p ≤ G.text.length := by omega
    have hnot_gt : ¬ G.text.length < p := by omega
    have hnot_lt : ¬ q < p := by omega
    simp only [hp0, hnot_lt, hnot_gt, or_self, ↓reduceIte]
    rw [substring1_eq_take_drop G.text hp1 hpq]
    set G' := G.orderByLength
    have htext : G'.text = G.text := G.orderByLength_text
    have hmono : Monotone G'.expLen := G.orderByLength_monotone_expLen
    dsimp only [FRASIndex.build]
    rw [SparseBitVector.efRank_eq_rank1, SparseBitVector.efSelectZero_eq_select1Zero,
      frasSymLen_sparse_eq_symLen G' hmono]
    have hint := rank1_select1_interval G'.text_length_pos (startRuleBits G')
      (startRuleBits_zero G') hp1
    obtain ⟨hr1, hrw, hlo, hhi⟩ := hint
    set r := rank1 (startRuleBits G') p
    have hrS : r ≤ (G'.rhs G'.start).length := by rwa [weight_startRuleBits] at hrw
    have hsel : select1Zero (startRuleBits G') r = startPos G' (r - 1) :=
      select1Zero_startRuleBits G' hr1 hrS
    rw [hsel] at hlo ⊢
    rw [extractFromSyms_eq G' (extractFromSym G' G'.symLen) ((G'.rhs G'.start).drop (r - 1))
      (fun s _ p' l' hp'1 hp'le ↦ extractFromSym_eq G' s hp'1 hp'le)
      (p - startPos G' (r - 1)) (q + 1 - p) (by omega)]
    rw [← htext, SLP.text_eq_expand_start, G'.expand_eq_flatMap]
    have hsplit : G'.rhs G'.start =
        (G'.rhs G'.start).take (r - 1) ++ (G'.rhs G'.start).drop (r - 1) :=
      (List.take_append_drop (r - 1) _).symm
    conv_rhs => rw [hsplit, List.flatMap_append]
    have hpref_len : (((G'.rhs G'.start).take (r - 1)).flatMap G'.expandSym).length =
        startPos G' (r - 1) := by
      rw [List.length_flatMap, startPos]; rfl
    conv_rhs =>
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hpref_len]; omega), List.nil_append,
        hpref_len]
    congr 2
    omega

/-! ### Formalization Note 2: Literal 1-Based Algorithm 2 Line 447 (`main.tex:447` vs `113, 407`) -/

/-- Literal 1-based Algorithm 2 (`main.tex:434-465`) using 1-based `select1` (per `main.tex:113,
407`: "Indexes start at 1") and literal line 447 `p ← p - select1(B_S, r)` (without `+ 1`). -/
@[expose] def modifiedFolkloreLiteral1Based (G : SLP α) (p : ℕ) : Option α :=
  let idx := FRASIndex.build G
  let r := rank1 idx.bs p
  match (G.rhs G.start)[r - 1]? with
  | none => none
  | some sym =>
    let p' := p - select1 idx.bs r
    (modifiedFolkloreDescend G (frasSymLen idx.uniqueLen (rank1 idx.bx)) sym p').1

/-- Concrete valid, reduced, length-ordered CNF/SLP grammar deriving `"aba"` (`X_0 → 'a'`,
`X_1 → 'b'`, `X_2 → X_0 X_1`, `S = X_3 → X_2 X_0`). -/
@[expose] def abaCNF : SLP Char where
  numRules := 4
  start := ⟨3, by omega⟩
  rhs i :=
    if i.val = 0 then [.terminal 'a']
    else if i.val = 1 then [.terminal 'b']
    else if i.val = 2 then [.nonterminal ⟨0, by omega⟩, .nonterminal ⟨1, by omega⟩]
    else [.nonterminal ⟨2, by omega⟩, .nonterminal ⟨0, by omega⟩]
  rhs_ne_nil i := by
    split_ifs <;> simp
  acyclic i j hmem := by
    split_ifs at hmem with h0 h1 h2
    · simp at hmem
    · simp at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hmem
      rcases hmem with rfl | rfl <;> (dsimp only; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hmem
      have hi := i.isLt
      rcases hmem with rfl | rfl <;> (dsimp only; omega)

/-- `abaCNF` satisfies all standing and local hypotheses of Algorithm 2: CNF, no useless rules,
length-ordered with `S` last, deriving `"aba"`. -/
theorem abaCNF_valid :
    abaCNF.IsCNF ∧ abaCNF.IsNoUselessRules ∧ abaCNF.IsLengthOrdered ∧
    abaCNF.text = ['a', 'b', 'a'] := by
  have hnum : abaCNF.numRules = 4 := rfl
  let i0 : Fin abaCNF.numRules := ⟨0, by rw [hnum]; omega⟩
  let i1 : Fin abaCNF.numRules := ⟨1, by rw [hnum]; omega⟩
  let i2 : Fin abaCNF.numRules := ⟨2, by rw [hnum]; omega⟩
  let i3 : Fin abaCNF.numRules := ⟨3, by rw [hnum]; omega⟩
  have h0 : abaCNF.expand i0 = ['a'] := by rw [abaCNF.expand_eq_flatMap]; rfl
  have h1 : abaCNF.expand i1 = ['b'] := by rw [abaCNF.expand_eq_flatMap]; rfl
  have h2 : abaCNF.expand i2 = ['a', 'b'] := by
    rw [abaCNF.expand_eq_flatMap]
    have hr : abaCNF.rhs i2 = [.nonterminal i0, .nonterminal i1] := rfl
    rw [hr]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      h0, h1]
    rfl
  have h3 : abaCNF.expand i3 = ['a', 'b', 'a'] := by
    rw [abaCNF.expand_eq_flatMap]
    have hr : abaCNF.rhs i3 = [.nonterminal i2, .nonterminal i0] := rfl
    rw [hr]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      h2, h0]
    rfl
  refine ⟨?_, ?_, ?_, h3⟩
  · rw [SLP.isCNF_iff]
    intro i
    by_cases hc0 : i.val = 0
    · exact Or.inl ⟨'a', by simp [abaCNF, hc0]⟩
    · by_cases hc1 : i.val = 1
      · exact Or.inl ⟨'b', by simp [abaCNF, hc1]⟩
      · by_cases hc2 : i.val = 2
        · exact Or.inr ⟨i0, i1, by simp [abaCNF, i0, i1, hc2]⟩
        · exact Or.inr ⟨i2, i0, by simp [abaCNF, i2, i0, hc0, hc1, hc2]⟩
  · rw [SLP.isNoUselessRules_iff]
    intro j
    have hj : j.val < 4 := by simpa [hnum] using j.isLt
    have h32 : abaCNF.DirectDep i3 i2 := by
      change Symbol.nonterminal i2 ∈ [Symbol.nonterminal i2, Symbol.nonterminal i0]
      exact List.mem_cons_self
    have h30 : abaCNF.DirectDep i3 i0 := by
      change Symbol.nonterminal i0 ∈ [Symbol.nonterminal i2, Symbol.nonterminal i0]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have h21 : abaCNF.DirectDep i2 i1 := by
      change Symbol.nonterminal i1 ∈ [Symbol.nonterminal i0, Symbol.nonterminal i1]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    by_cases hc0 : j.val = 0
    · have : j = i0 := Fin.ext hc0
      rw [this]; exact Relation.ReflTransGen.single h30
    · by_cases hc1 : j.val = 1
      · have : j = i1 := Fin.ext hc1
        rw [this]; exact (Relation.ReflTransGen.single h32).tail h21
      · by_cases hc2 : j.val = 2
        · have : j = i2 := Fin.ext hc2
          rw [this]; exact Relation.ReflTransGen.single h32
        · have : j = i3 := Fin.ext (by change j.val = 3; omega)
          rw [this]; exact Relation.ReflTransGen.refl
  · rw [SLP.isLengthOrdered_iff]
    refine ⟨?_, rfl⟩
    have hel : ∀ i : Fin abaCNF.numRules, abaCNF.expLen i = match i.val with
        | 0 => 1 | 1 => 1 | 2 => 2 | _ => 3 := by
      intro i
      have hi : i.val < 4 := by simpa [hnum] using i.isLt
      by_cases hc0 : i.val = 0
      · have : i = i0 := Fin.ext hc0; rw [this, SLP.expLen_eq_length_expand, h0]; rfl
      · by_cases hc1 : i.val = 1
        · have : i = i1 := Fin.ext hc1; rw [this, SLP.expLen_eq_length_expand, h1]; rfl
        · by_cases hc2 : i.val = 2
          · have : i = i2 := Fin.ext hc2; rw [this, SLP.expLen_eq_length_expand, h2]; rfl
          · have : i = i3 := Fin.ext (by change i.val = 3; omega)
            rw [this, SLP.expLen_eq_length_expand, h3]; rfl
    intro a b hab
    rw [hel a, hel b]
    have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
      have : a.val < 4 := by simpa [hnum] using a.isLt
      omega
    have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by
      have : b.val < 4 := by simpa [hnum] using b.isLt
      omega
    have hle : a.val ≤ b.val := hab
    rcases ha with h | h | h | h <;> rcases hb with h' | h' | h' | h' <;> simp [h, h'] at hle ⊢

/-- Counterexample to literal 1-based Algorithm 2 line 447 (`p ← p - select(B_S, r)` under
1-based `select`, `main.tex:113, 407, 447`): on the valid reduced length-ordered CNF/SLP `abaCNF`
deriving `"aba"`, querying `p = 2` computes `p' = 2 - 1 = 1` and returns `'a'` instead of
`T[2] = 'b'`. -/
theorem modifiedFolkloreLiteral1Based_counterexample :
    modifiedFolkloreLiteral1Based abaCNF 2 = some 'a' ∧
    modifiedFolkloreLiteral1Based abaCNF 2 ≠
      some (abaCNF.text[1]'(by rw [abaCNF_valid.2.2.2]; decide)) := by
  have hnum : abaCNF.numRules = 4 := rfl
  let i0 : Fin abaCNF.numRules := ⟨0, by rw [hnum]; omega⟩
  let i1 : Fin abaCNF.numRules := ⟨1, by rw [hnum]; omega⟩
  let i2 : Fin abaCNF.numRules := ⟨2, by rw [hnum]; omega⟩
  have hmono : Monotone abaCNF.expLen := ((SLP.isLengthOrdered_iff _).mp abaCNF_valid.2.2.1).1
  have htext : abaCNF.text = ['a', 'b', 'a'] := abaCNF_valid.2.2.2
  have h0 : abaCNF.expand i0 = ['a'] := by rw [abaCNF.expand_eq_flatMap]; rfl
  have h1 : abaCNF.expand i1 = ['b'] := by rw [abaCNF.expand_eq_flatMap]; rfl
  have h2 : abaCNF.expand i2 = ['a', 'b'] := by
    rw [abaCNF.expand_eq_flatMap]
    have hr : abaCNF.rhs i2 = [.nonterminal i0, .nonterminal i1] := rfl
    rw [hr]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      h0, h1]
    rfl
  have hsp0 : startPos abaCNF 0 = 0 := rfl
  have hsp1 : startPos abaCNF 1 = 2 := by
    rw [startPos_succ abaCNF (by decide : 0 < (abaCNF.rhs abaCNF.start).length), hsp0, Nat.zero_add]
    change (abaCNF.expand i2).length = 2
    rw [h2]; rfl
  have hrk : rank1 (startRuleBits abaCNF) 2 = 1 := by
    refine rank1_eq_of_bounds (startRuleBits abaCNF) (by rw [weight_startRuleBits]; decide) ?_ ?_
    · intro _; rw [select1Zero_startRuleBits abaCNF (le_refl 1) (by decide)]; simp [hsp0]
    · intro _; rw [select1Zero_startRuleBits abaCNF (by decide) (by decide)]; simp [hsp1]
  have hsel1 : select1 (startRuleBits abaCNF) 1 = 1 := by
    rw [select1_eq_select1Zero_add_one _ (le_refl 1) (by rw [weight_startRuleBits]; decide),
      select1Zero_startRuleBits abaCNF (le_refl 1) (by decide), hsp0]
  have hlit : modifiedFolkloreLiteral1Based abaCNF 2 = some 'a' := by
    unfold modifiedFolkloreLiteral1Based FRASIndex.build
    dsimp only
    rw [hrk, hsel1, frasSymLen_eq_symLen abaCNF hmono]
    change (modifiedFolkloreDescend abaCNF abaCNF.symLen (.nonterminal i2) 1).1 = some 'a'
    rw [modifiedFolkloreDescend_eq abaCNF (.nonterminal i2) (le_refl 1)
      (by change 1 ≤ (abaCNF.expand i2).length; rw [h2]; decide)]
    simp [h2]
  refine ⟨hlit, ?_⟩
  rw [hlit]
  have hb : abaCNF.text[1]'(by rw [htext]; decide) = 'b' := by simp [htext]
  rw [hb]
  decide

end Papers.arxiv_2407_08190
