module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09847.PhasePatterns
public import Papers.arxiv_2409_09847.SmallPlateaus
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Phase Disjointness and Additive Pattern-Complexity Decomposition

This module proves that the nine $4 \times 4$ phase sets $P_{i,j}(T, 4 \times 4)$
($i, j \in \{1, 2, 3\}$) each have cardinality $14$ and are pairwise disjoint (Example
`ex:disjointPij`), lifts pairwise disjointness to all dimensions $m, n \ge 4$ (Lemma
`lemma:disjointPij`), and establishes the additive cardinality sum
$|P(T, m \times n)| = \sum_{i=1}^3 \sum_{j=1}^3 |P_{i,j}(T, m \times n)|$ from Section 2 of
Johan Nilsson, *The Pattern Complexity of the Squiral Tiling* (`arXiv:2409.09847v1`), in Lean
with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_09847.substFourBit`, `Papers.arxiv_2409_09847.substFourRow`,
  `Papers.arxiv_2409_09847.substFourCode`,
  `Papers.arxiv_2409_09847.phasePatternFourTrieAux`,
  `Papers.arxiv_2409_09847.phasePatternFourTrie`.
- `Papers.arxiv_2409_09847.ncard_phasePatterns_four_four`: $|P_{i,j}(T, 4 \times 4)| = 14$.
- `Papers.arxiv_2409_09847.pairwiseDisjoint_phasePatterns_four`: pairwise disjointness for
  $4 \times 4$ (Example `ex:disjointPij`).
- `Papers.arxiv_2409_09847.pairwiseDisjoint_phasePatterns`: pairwise disjointness for all
  $m, n \ge 4$.
- `Papers.arxiv_2409_09847.lemma_disjointPij`: full Lemma `lemma:disjointPij`.
- `Papers.arxiv_2409_09847.ncard_squiralPatterns_eq_sum_phasePatterns`: additive cardinality
  sum for $m, n \ge 4$.

## Source correspondence

- `squiral.tex`:
  - Section 2: `ncard_phasePatterns_four_four`,
    `pairwiseDisjoint_phasePatterns_four`.
  - Section 2:
    `pairwiseDisjoint_phasePatterns`, `lemma_disjointPij`,
    `ncard_squiralPatterns_eq_sum_phasePatterns`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-- Single bit of $\mu(Z)[i, j, 4 \times 4]$ at entry $(u, v)$ computed from the $4$-bit code $c$
of $Z$. -/
@[expose] def substFourBit (i j c u v : ℕ) : ℕ :=
  let r := (i - 1 + u) / 3
  let dr := (i - 1 + u) % 3
  let col := (j - 1 + v) / 3
  let dc := (j - 1 + v) % 3
  let z := (c / (2 ^ ((1 - r) * 2 + (1 - col)))) % 2
  let b := if dr ≠ 1 ∧ dc ≠ 1 then 1 else 0
  if z = 0 then b else 1 - b

/-- Row bitmask of row $u$ of $\mu(Z)[i, j, 4 \times 4]$ computed from the $4$-bit code $c$. -/
@[expose] def substFourRow (i j c u : ℕ) : ℕ :=
  ((substFourBit i j c u 0 * 2 + substFourBit i j c u 1) * 2 +
    substFourBit i j c u 2) * 2 + substFourBit i j c u 3

/-- Fast pure-arithmetic encoding of $\mu(Z)[i, j, 4 \times 4]$ from a $4$-bit $2 \times 2$
pattern code $c$. -/
@[expose] def substFourCode (i j c : ℕ) : ℕ :=
  ((substFourRow i j c 0 * 16 + substFourRow i j c 1) * 16 +
    substFourRow i j c 2) * 16 + substFourRow i j c 3

/-- Parameterized `BitTrie` of $4 \times 4$ phase-shifted pattern codes built from a list $L$ of
$2 \times 2$ pattern codes. -/
@[expose] def phasePatternFourTrieAux (L : List ℕ) (i j : ℕ) : BitTrie :=
  BitTrie.insertList 16 (L.map (substFourCode i j)) .empty

/-- Fast `BitTrie` of pattern codes of `phasePatterns i j 4 4`, computed directly from the $14$
patterns in $P(T_2, 2 \times 2)$. -/
@[expose] def phasePatternFourTrie (i j : ℕ) : BitTrie :=
  phasePatternFourTrieAux ((tileTrie 2 2 2).toList (2 * 2)) i j

private theorem substFourBit_lt (i j c u v : ℕ) : substFourBit i j c u v < 2 := by
  dsimp only [substFourBit]
  split_ifs <;> omega

private theorem substFourRow_lt (i j c u : ℕ) : substFourRow i j c u < 16 := by
  have b0 := substFourBit_lt i j c u 0
  have b1 := substFourBit_lt i j c u 1
  have b2 := substFourBit_lt i j c u 2
  have b3 := substFourBit_lt i j c u 3
  unfold substFourRow
  omega

private theorem substFourCode_lt (i j c : ℕ) : substFourCode i j c < 2 ^ 16 := by
  have r0 := substFourRow_lt i j c 0
  have r1 := substFourRow_lt i j c 1
  have r2 := substFourRow_lt i j c 2
  have r3 := substFourRow_lt i j c 3
  unfold substFourCode
  omega

private theorem substFourCode_eq_patternCode {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3)
    (Z : Matrix (Fin 2) (Fin 2) (Fin 2)) :
    substFourCode i j (patternCode Z) =
      patternCode (submatrixAt (substMatrix Z) (i - 1) (j - 1) 4 4
        (by have := (Finset.mem_Icc.mp hi).2; omega)
        (by have := (Finset.mem_Icc.mp hj).2; omega)) := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have hcode : ∀ (u v : Fin 4),
      (patternCode Z / 2 ^ ((1 - (i - 1 + u.1) / 3) * 2 + (1 - (j - 1 + v.1) / 3))) % 2 =
        (Z ⟨(i - 1 + u.1) / 3, by omega⟩ ⟨(j - 1 + v.1) / 3, by omega⟩).1 := by
    intro u v
    have hr : (i - 1 + u.1) / 3 < 2 := by omega
    have hc : (j - 1 + v.1) / 3 < 2 := by omega
    have hdec := decodePattern_patternCode Z
    have hentry := congrFun (congrFun hdec ⟨(i - 1 + u.1) / 3, hr⟩) ⟨(j - 1 + v.1) / 3, hc⟩
    simp only [decodePattern_apply] at hentry
    have hfin := congrArg Fin.val hentry
    dsimp only at hfin
    rw [← hfin]
    have hpow : 2 ^ ((1 - (i - 1 + u.1) / 3) * 2 + (1 - (j - 1 + v.1) / 3)) =
        2 ^ ((2 - 1 - (i - 1 + u.1) / 3) * 2) * 2 ^ (2 - 1 - (j - 1 + v.1) / 3) := by
      rw [← pow_add]
    rw [hpow, Nat.div_div_eq_div_mul]
  have hentry_eq : ∀ (u v : Fin 4),
      substFourBit i j (patternCode Z) u.1 v.1 =
        (submatrixAt (substMatrix Z) (i - 1) (j - 1) 4 4
          (by omega) (by omega) u v).1 := by
    intro u v
    dsimp only [substFourBit]
    rw [hcode u v]
    simp only [submatrixAt_apply, substMatrix_apply]
    set a := Z ⟨(i - 1 + u.1) / 3, by omega⟩ ⟨(j - 1 + v.1) / 3, by omega⟩
    have ha : a.1 = 0 ∨ a.1 = 1 := by omega
    rcases ha with ha0 | ha1
    · have ha' : a = 0 := Fin.ext ha0
      rw [ha0, ha']
      simp only [↓reduceIte, squiralBlock_zero_apply]
      split_ifs <;> simp
    · have ha' : a = 1 := Fin.ext ha1
      rw [ha1, ha']
      change (1 - if (i - 1 + u.1) % 3 ≠ 1 ∧ (j - 1 + v.1) % 3 ≠ 1 then 1 else 0) =
        (squiralBlock 1 ⟨(i - 1 + u.1) % 3, Nat.mod_lt _ (by omega)⟩
          ⟨(j - 1 + v.1) % 3, Nat.mod_lt _ (by omega)⟩).1
      rw [squiralBlock_one_apply, squiralBlock_zero_apply]
      split_ifs <;> decide
  have hrow_eq (u : Fin 4) :
      substFourRow i j (patternCode Z) u.1 =
        rowMask (submatrixAt (substMatrix Z) (i - 1) (j - 1) 4 4
          (by omega) (by omega)) u := by
    unfold substFourRow
    rw [rowMask_four, ← hentry_eq u 0, ← hentry_eq u 1, ← hentry_eq u 2, ← hentry_eq u 3]
    rfl
  unfold substFourCode
  rw [patternCode_four, ← hrow_eq 0, ← hrow_eq 1, ← hrow_eq 2, ← hrow_eq 3]
  rfl

private theorem phasePatternFourTrieAux_spec (L : List ℕ)
    (hL : ∀ c, c ∈ L ↔ ∃ Z ∈ finitePatterns (squiralSupertile 2) 2 2, patternCode Z = c)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3) :
    (phasePatternFourTrieAux L i j).WF 16 ∧
      ∀ code, (phasePatternFourTrieAux L i j).mem 16 code = true ↔
        code ∈ patternCode '' phasePatterns i j 4 4 := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  unfold phasePatternFourTrieAux
  refine ⟨BitTrie.wf_insertList _ (BitTrie.wf_empty 16), fun code ↦ ?_⟩
  have hlt : ∀ y ∈ L.map (substFourCode i j), y < 2 ^ 16 := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨c, _, rfl⟩
    exact substFourCode_lt i j c
  rw [BitTrie.mem_insertList _ hlt (BitTrie.wf_empty 16), BitTrie.mem_empty]
  simp only [Bool.false_eq_true, or_false, List.mem_map, hL, Set.mem_image,
    mem_phasePatterns, mem_squiralPatterns, mem_finitePatterns]
  constructor
  · rintro ⟨c, ⟨Z, hZ, rfl⟩, rfl⟩
    rw [substFourCode_eq_patternCode hi hj Z]
    have hZ' : Z ∈ squiralPatterns 2 2 := by
      rw [squiralPatterns_two_two_eq, mem_finitePatterns]
      exact hZ
    rw [mem_squiralPatterns] at hZ'
    obtain ⟨r₀, c₀, rfl⟩ := hZ'
    let Y : Matrix (Fin 4) (Fin 4) (Fin 2) :=
      Matrix.of fun u v ↦ squiralTiling (r₀ + u.1, c₀ + v.1)
    refine ⟨phaseShiftSubmatrix Y i j, ⟨Y, ⟨r₀, c₀, rfl⟩, rfl⟩, ?_⟩
    congr 1
    refine Matrix.ext fun u v ↦ ?_
    simp only [submatrixAt_apply, phaseShiftSubmatrix_apply, substMatrix_apply, Matrix.of_apply, Y]
    have himod : (i - 1) % 3 = i - 1 := by omega
    have hjmod : (j - 1) % 3 = j - 1 := by omega
    congr 1
    · rw [himod, hjmod]
    · exact Fin.ext (by change ((i - 1) % 3 + u.1) % 3 = (i - 1 + u.1) % 3; rw [himod])
    · exact Fin.ext (by change ((j - 1) % 3 + v.1) % 3 = (j - 1 + v.1) % 3; rw [hjmod])
  · rintro ⟨_, ⟨X, ⟨r₀, c₀, rfl⟩, rfl⟩, rfl⟩
    let Z : Matrix (Fin 2) (Fin 2) (Fin 2) :=
      Matrix.of fun u v ↦ squiralTiling (r₀ + u.1, c₀ + v.1)
    have hZ : ∃ r c hr hc, submatrixAt (squiralSupertile 2) r c 2 2 hr hc = Z := by
      rw [← mem_finitePatterns, ← squiralPatterns_two_two_eq, mem_squiralPatterns]
      exact ⟨r₀, c₀, rfl⟩
    refine ⟨patternCode Z, ⟨Z, hZ, rfl⟩, ?_⟩
    rw [substFourCode_eq_patternCode hi hj Z]
    congr 1
    refine Matrix.ext fun u v ↦ ?_
    simp only [submatrixAt_apply, phaseShiftSubmatrix_apply, substMatrix_apply, Matrix.of_apply, Z]
    have himod : (i - 1) % 3 = i - 1 := by omega
    have hjmod : (j - 1) % 3 = j - 1 := by omega
    congr 1
    · rw [himod, hjmod]
    · exact Fin.ext (by change (i - 1 + u.1) % 3 = ((i - 1) % 3 + u.1) % 3; rw [himod])
    · exact Fin.ext (by change (j - 1 + v.1) % 3 = ((j - 1) % 3 + v.1) % 3; rw [hjmod])

/-- Each of the nine $4 \times 4$ phase sets has cardinality $14$. -/
theorem ncard_phasePatterns_four_four {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3) :
    (phasePatterns i j 4 4).ncard = 14 := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  rw [ncard_phasePatterns_eq_squiralPatterns (p := 2) (q := 2)
    (by omega) (by omega) hi hj (by omega) (by omega)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)]
  exact ncard_squiralPatterns_two_two

private def phaseFourList : List (ℕ × ℕ) :=
  [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]

private def checkPhaseFourDisjointAux (L : List ℕ) : Bool :=
  let tries := phaseFourList.map fun p ↦ (p, phasePatternFourTrieAux L p.1 p.2)
  tries.all fun (p₁, t₁) ↦
    tries.all fun (p₂, t₂) ↦
      p₁ == p₂ || t₁.disjoint t₂

private theorem pairwiseDisjoint_phasePatterns_four_of_aux (L : List ℕ)
    (hL : ∀ c, c ∈ L ↔ ∃ Z ∈ finitePatterns (squiralSupertile 2) 2 2, patternCode Z = c)
    (hcheck : checkPhaseFourDisjointAux L = true) :
    ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ phasePatterns p.1 p.2 4 4) := by
  unfold checkPhaseFourDisjointAux at hcheck
  simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    Bool.or_eq_true, beq_iff_eq] at hcheck
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro Y hY₁ hY₂
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc] at hp₁ hp₂
  have hp₁' : p₁ ∈ phaseFourList := by
    rcases p₁ with ⟨i₁, j₁⟩
    simp only [phaseFourList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  have hp₂' : p₂ ∈ phaseFourList := by
    rcases p₂ with ⟨i₂, j₂⟩
    simp only [phaseFourList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  have h1 := phasePatternFourTrieAux_spec L hL (Finset.mem_Icc.mpr hp₁.1) (Finset.mem_Icc.mpr hp₁.2)
  have h2 := phasePatternFourTrieAux_spec L hL (Finset.mem_Icc.mpr hp₂.1) (Finset.mem_Icc.mpr hp₂.2)
  have hc₁ : (phasePatternFourTrieAux L p₁.1 p₁.2).mem 16 (patternCode Y) = true :=
    (h1.2 _).mpr ⟨Y, hY₁, rfl⟩
  have hc₂ : (phasePatternFourTrieAux L p₂.1 p₂.2).mem 16 (patternCode Y) = true :=
    (h2.2 _).mpr ⟨Y, hY₂, rfl⟩
  rcases hcheck (p₁, phasePatternFourTrieAux L p₁.1 p₁.2) p₁ hp₁' rfl
      (p₂, phasePatternFourTrieAux L p₂.1 p₂.2) p₂ hp₂' rfl with heq | hdisj
  · exact hne heq
  · exact BitTrie.disjoint_of_disjoint h1.1 h2.1 hdisj (patternCode Y) ⟨hc₁, hc₂⟩

/-- The nine $4 \times 4$ phase sets $P_{i,j}(T, 4 \times 4)$ for $(i, j) \in \{1, 2, 3\}^2$ are
pairwise disjoint. -/
theorem pairwiseDisjoint_phasePatterns_four :
    ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ phasePatterns p.1 p.2 4 4) := by
  have ⟨hwf2, hspec2⟩ := tileTrie_spec (k := 2) (m := 2) (n := 2) (by omega) (by omega)
  exact pairwiseDisjoint_phasePatterns_four_of_aux ((tileTrie 2 2 2).toList (2 * 2))
    (fun c ↦ (BitTrie.mem_toList hwf2).trans (hspec2 c)) (by decide)

/-- Pairwise disjointness of the nine phase sets $P_{i,j}(T, m \times n)$ for all $m, n \ge 4$. -/
theorem pairwiseDisjoint_phasePatterns {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ phasePatterns p.1 p.2 m n) := by
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro Y hY₁ hY₂
  have hsub₁ := submatrixAt_zero_mem_phasePatterns hm hn hY₁
  have hsub₂ := submatrixAt_zero_mem_phasePatterns hm hn hY₂
  exact Set.disjoint_left.mp (pairwiseDisjoint_phasePatterns_four hp₁ hp₂ hne) hsub₁ hsub₂

/-- Complete phase-decomposition theorem for $m, n \ge 4$: $P(T, m \times n)$ is the union of
the nine sets $P_{i,j}(T, m \times n)$ for $i, j \in \{1, 2, 3\}$, and these nine sets are
nonempty and pairwise disjoint. -/
theorem lemma_disjointPij {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    squiralPatterns m n =
        (⋃ i ∈ Finset.Icc 1 3, ⋃ j ∈ Finset.Icc 1 3, phasePatterns i j m n) ∧
      (∀ i ∈ Finset.Icc 1 3, ∀ j ∈ Finset.Icc 1 3, (phasePatterns i j m n).Nonempty) ∧
      ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun p ↦ phasePatterns p.1 p.2 m n) :=
  ⟨squiralPatterns_eq_biUnion_phasePatterns m n,
    fun i _ j _ ↦ phasePatterns_nonempty i j m n,
    pairwiseDisjoint_phasePatterns hm hn⟩

/-- Additive cardinality decomposition for $m, n \ge 4$:
$|P(T, m \times n)| = \sum_{i=1}^3 \sum_{j=1}^3 |P_{i,j}(T, m \times n)|$. -/
theorem ncard_squiralPatterns_eq_sum_phasePatterns {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (squiralPatterns m n).ncard =
      ∑ i ∈ Finset.Icc 1 3, ∑ j ∈ Finset.Icc 1 3, (phasePatterns i j m n).ncard := by
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 3 ×ˢ Finset.Icc 1 3
  have hunion : squiralPatterns m n = ⋃ p ∈ (S : Set (ℕ × ℕ)), phasePatterns p.1 p.2 m n := by
    rw [squiralPatterns_eq_biUnion_phasePatterns m n]
    ext Y
    simp only [Set.mem_iUnion, Finset.mem_coe, S, Finset.mem_product, Prod.exists]
    tauto
  rw [hunion, S.finite_toSet.ncard_biUnion (fun p _ ↦ phasePatterns_finite p.1 p.2 m n)
    (pairwiseDisjoint_phasePatterns hm hn), finsum_mem_coe_finset, Finset.sum_product]

end Papers.arxiv_2409_09847
