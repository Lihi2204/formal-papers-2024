module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Admissable sets do not exist
   for all parameters", arXiv:2403.00478, https://arxiv.org/abs/2403.00478. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00478.Basic
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

import Mathlib.Tactic.FinCases

/-!
# Upper Bound for $I(m, m - 2)$ Admissible Sets

This module formalizes Section 3 of Luke Pebody, *Admissible sets do not exist for all
parameters* (`arXiv:2403.00478`), establishing via a $3$-uniform $8$-color hypergraph Ramsey
argument that $I(m, m - 2)$ admissible sets exist for only finitely many $m$.

## Main declarations

- `Papers.arxiv_2403_00478.complPair`: complement `[m] \ {i, j}` of a pair of coordinates.
- `Papers.arxiv_2403_00478.missingPairVec`: the unique vector $v(i, j)$ in an $I(m, m - 2)$
  set whose zero coordinates are `{i, j}` (for `i < j`).
- `Papers.arxiv_2403_00478.tripleColorEncode`, `Papers.arxiv_2403_00478.tripleColorDecode`,
  `Papers.arxiv_2403_00478.tripleColoring`: the $8$-coloring on $3$-element subsets
  `{i < j < k} ⊆ [m]` given by `(v(i, j) k, v(i, k) j, v(j, k) i)` and its coordinate decoder.
- `Papers.arxiv_2403_00478.isThreeClash_left_anchor`,
  `Papers.arxiv_2403_00478.isThreeClash_right_anchor`: three-element clashes from left- and
  right-anchored quadruples under equal-coordinate triple colors.
- `Papers.arxiv_2403_00478.card_le_three_of_isUniformMono`,
  `Papers.arxiv_2403_00478.card_le_five_of_isUniformMono`: upper bounds on monochromatic
  subsets of any color in `Fin 8` (at most `3` for the first six colors and at most `5` for
  `121` and `212`).
- `Papers.arxiv_2403_00478.le_three_of_const_tripleColoring`,
  `Papers.arxiv_2403_00478.le_five_of_const_tripleColoring`: global constant-coloring bounds
  (`m ≤ 3` and `m ≤ 5`).
- `Papers.arxiv_2403_00478.ramseyThreeTripleBound`,
  `Papers.arxiv_2403_00478.four_le_ramseyThreeTripleBound`,
  `Papers.arxiv_2403_00478.no_isIAdmissible_sub_two_of_le_hypergraphRamsey`: Ramsey threshold
  `R^{(3)}(4, 4, 4, 4, 4, 4, 6, 6)` beyond which no $I(m, m - 2)$ admissible set exists.
- `Papers.arxiv_2403_00478.exI31`, `Papers.arxiv_2403_00478.isIAdmissible_exI31`,
  `Papers.arxiv_2403_00478.tripleColoring_exI31`: concrete `I(3, 1)` witness achieving
  `m = 3` under constant color `0` (`111`).
- `Papers.arxiv_2403_00478.exI42Color112`, `Papers.arxiv_2403_00478.isI_exI42Color112`,
  `Papers.arxiv_2403_00478.tripleColoring_exI42Color112`,
  `Papers.arxiv_2403_00478.not_isThreeClash_exI42Color112_right_anchor`,
  `Papers.arxiv_2403_00478.isThreeClash_exI42Color112_left_anchor`: explicit `I(4, 2)`
  counterexample of constant colour `112` verifying that `{v(1, 4), v(2, 4), v(3, 4)}` do not
  clash while `{v(1, 2), v(1, 3), v(1, 4)}` do.

## Source correspondence

Corresponds to Section 3 (`admissable.tex:219-254`) of `arXiv:2403.00478`:
- `admissable.tex:220-223`: `missingPairVec`, `tripleColorEncode`, `tripleColoring`.
- Lemma 7 (`\label{L:triples}`, `admissable.tex:225-241`): `card_le_three_of_isUniformMono`,
  `card_le_five_of_isUniformMono`, `le_three_of_const_tripleColoring`,
  `le_five_of_const_tripleColoring`.
- Corollary 8 (`\label{C:mic}`, `admissable.tex:245-254`): `ramseyThreeTripleBound`,
  `no_isIAdmissible_sub_two_of_le_hypergraphRamsey`.

## Formalization Notes

In the proof of Lemma 7 (`admissable.tex:231-234`), it is stated that if all triples have colour
`111` or `112` and $m \ge 4$, then $v(1, 4)$, $v(2, 4)$, $v(3, 4)$ clash. For colour `112`,
however, $v(1, 4)_2 = 1$, $v(2, 4)_2 = 0$, and $v(3, 4)_2 = 2$, so coordinate $2$ has two
distinct nonzero entries and those three vectors do not clash (`exI42Color112` and
`not_isThreeClash_exI42Color112_right_anchor`). Lemma 7 itself holds: for colour `112` (as well as
`111`, `221`, and `222`), the vectors $v(1, 2)$, $v(1, 3)$, $v(1, 4)$ form a three-element clash
(`isThreeClash_exI42Color112_left_anchor`), while $v(1, 4)$, $v(2, 4)$, $v(3, 4)$ clash for
`111`, `122`, `211`, and `222`.
-/

@[expose] public section

namespace Papers.arxiv_2403_00478

/-! ### 1. Missing-Pair Vectors $v(i, j)$ in $I(m, m - 2)$ -/

section MissingPairVectors

/-- Complement of the coordinate pair `{i, j}` inside `Fin m`. -/
def complPair {m : ℕ} (i j : Fin m) : Finset (Fin m) :=
  Finset.univ \ {i, j}

/-- Definitional equality for `complPair`. -/
lemma complPair_def {m : ℕ} (i j : Fin m) :
    complPair i j = Finset.univ \ {i, j} := rfl

/-- Membership characterization for `complPair`. -/
@[simp, grind =]
lemma mem_complPair {m : ℕ} {i j x : Fin m} :
    x ∈ complPair i j ↔ x ≠ i ∧ x ≠ j := by
  simp [complPair]

/-- Symmetry of `complPair` in `i` and `j`. -/
lemma complPair_comm {m : ℕ} (i j : Fin m) :
    complPair i j = complPair j i := by
  ext x
  simp [and_comm]

/-- Cardinality of `complPair i j` when `i ≠ j`: `m - 2`. -/
lemma card_complPair {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (complPair i j).card = m - 2 := by
  rw [complPair, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hij]

/-- Unique vector `v(i, j)` in an `I(m, m - 2)` set `A` with support `Finset.univ \ {i, j}`,
defined for `i < j`. -/
noncomputable def missingPairVec {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i j : Fin m} (hij : i < j) : Fin m → Fin 3 :=
  vecOfSupp hA (complPair i j) (card_complPair hij.ne)

/-- Definitional equality for `missingPairVec`. -/
lemma missingPairVec_def {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i j : Fin m} (hij : i < j) :
    missingPairVec hA hij = vecOfSupp hA (complPair i j) (card_complPair hij.ne) := rfl

/-- Every missing-pair vector `v(i, j)` belongs to `A`. -/
lemma missingPairVec_mem {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i j : Fin m} (hij : i < j) :
    missingPairVec hA hij ∈ A :=
  vecOfSupp_mem hA (card_complPair hij.ne)

/-- The support of `missingPairVec hA hij` equals `complPair i j`. -/
@[simp]
lemma vecSupp_missingPairVec {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i j : Fin m} (hij : i < j) :
    vecSupp (missingPairVec hA hij) = complPair i j :=
  vecSupp_vecOfSupp hA (card_complPair hij.ne)

/-- At coordinate `i`, `missingPairVec hA hij` vanishes. -/
@[simp]
lemma missingPairVec_apply_left {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i j : Fin m} (hij : i < j) :
    missingPairVec hA hij i = 0 := by
  by_contra hne
  have hmem : i ∈ complPair i j := by
    rw [← vecSupp_missingPairVec hA hij, mem_vecSupp]
    exact hne
  exact (mem_complPair.mp hmem).1 rfl

/-- At coordinate `j`, `missingPairVec hA hij` vanishes. -/
@[simp]
lemma missingPairVec_apply_right {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i j : Fin m} (hij : i < j) :
    missingPairVec hA hij j = 0 := by
  by_contra hne
  have hmem : j ∈ complPair i j := by
    rw [← vecSupp_missingPairVec hA hij, mem_vecSupp]
    exact hne
  exact (mem_complPair.mp hmem).2 rfl

/-- At any coordinate `x ∉ {i, j}`, `missingPairVec hA hij` is nonzero. -/
lemma missingPairVec_apply_ne {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i j x : Fin m} (hij : i < j) (hxi : x ≠ i) (hxj : x ≠ j) :
    missingPairVec hA hij x ≠ 0 := by
  rw [← mem_vecSupp, vecSupp_missingPairVec hA hij, mem_complPair]
  exact ⟨hxi, hxj⟩

/-- Characterization of zero coordinates of `missingPairVec`. -/
lemma missingPairVec_apply_eq_zero_iff {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsI m (m - 2) A) {i j x : Fin m} (hij : i < j) :
    missingPairVec hA hij x = 0 ↔ x = i ∨ x = j := by
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    exact missingPairVec_apply_ne hA hij hne.1 hne.2 hx
  · rintro (rfl | rfl)
    · exact missingPairVec_apply_left hA hij
    · exact missingPairVec_apply_right hA hij

/-- Distinct ordered pairs `(i₁, j₁) ≠ (i₂, j₂)` give distinct vectors
`v(i₁, j₁) ≠ v(i₂, j₂)`. -/
lemma missingPairVec_ne_of_pair_ne {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i₁ j₁ i₂ j₂ : Fin m} (hij₁ : i₁ < j₁) (hij₂ : i₂ < j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    missingPairVec hA hij₁ ≠ missingPairVec hA hij₂ := by
  refine vecOfSupp_ne_of_ne hA (card_complPair hij₁.ne) (card_complPair hij₂.ne) fun heq ↦ ?_
  have hmem₁ : i₁ ∉ complPair i₂ j₂ := by
    rw [← heq]
    simp
  have hmem₂ : j₁ ∉ complPair i₂ j₂ := by
    rw [← heq]
    simp
  have hmem₃ : i₂ ∉ complPair i₁ j₁ := by
    rw [heq]
    simp
  have hmem₄ : j₂ ∉ complPair i₁ j₁ := by
    rw [heq]
    simp
  simp only [mem_complPair, not_and, not_not] at hmem₁ hmem₂ hmem₃ hmem₄
  have hi₁ : i₁ = i₂ ∨ i₁ = j₂ := or_iff_not_imp_left.mpr hmem₁
  have hj₁ : j₁ = i₂ ∨ j₁ = j₂ := or_iff_not_imp_left.mpr hmem₂
  have hi₂ : i₂ = i₁ ∨ i₂ = j₁ := or_iff_not_imp_left.mpr hmem₃
  have hj₂ : j₂ = i₁ ∨ j₂ = j₁ := or_iff_not_imp_left.mpr hmem₄
  rcases hi₁ with hi | hi <;> rcases hj₁ with hj | hj
  · exact absurd (hi.trans hj.symm) hij₁.ne
  · exact hne (Prod.ext hi hj)
  · rcases hi₂ with h | h
    · exact absurd (h.trans hi) hij₂.ne
    · rw [hi, ← h] at hij₁
      exact absurd hij₁ (lt_asymm hij₂)
  · exact absurd (hi.trans hj.symm) hij₁.ne

private lemma missingPairVec_congr {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i₁ j₁ i₂ j₂ : Fin m} (hij₁ : i₁ < j₁) (hij₂ : i₂ < j₂) (hi : i₁ = i₂) (hj : j₁ = j₂) :
    missingPairVec hA hij₁ = missingPairVec hA hij₂ := by
  subst hi hj
  rfl

end MissingPairVectors

/-! ### 2. The 8-Coloring of Triples -/

section TripleColoring

/-- Explicit encoding of `{1, 2}^3` into `Fin 8`, mapping `(1,1,1) ↦ 0`, `(1,1,2) ↦ 1`,
`(1,2,2) ↦ 2`, `(2,1,1) ↦ 3`, `(2,2,1) ↦ 4`, `(2,2,2) ↦ 5`, `(1,2,1) ↦ 6`, `(2,1,2) ↦ 7`
(and defaulting to `0` if any entry is `0`). -/
def tripleColorEncode (a b c : Fin 3) : Fin 8 :=
  match a, b, c with
  | 1, 1, 1 => 0
  | 1, 1, 2 => 1
  | 1, 2, 2 => 2
  | 2, 1, 1 => 3
  | 2, 2, 1 => 4
  | 2, 2, 2 => 5
  | 1, 2, 1 => 6
  | 2, 1, 2 => 7
  | _, _, _ => 0

/-- Definitional equality for `tripleColorEncode`. -/
lemma tripleColorEncode_def (a b c : Fin 3) :
    tripleColorEncode a b c =
      match a, b, c with
      | 1, 1, 1 => 0
      | 1, 1, 2 => 1
      | 1, 2, 2 => 2
      | 2, 1, 1 => 3
      | 2, 2, 1 => 4
      | 2, 2, 2 => 5
      | 1, 2, 1 => 6
      | 2, 1, 2 => 7
      | _, _, _ => 0 := rfl

@[simp] lemma tripleColorEncode_111 : tripleColorEncode 1 1 1 = 0 := rfl
@[simp] lemma tripleColorEncode_112 : tripleColorEncode 1 1 2 = 1 := rfl
@[simp] lemma tripleColorEncode_122 : tripleColorEncode 1 2 2 = 2 := rfl
@[simp] lemma tripleColorEncode_211 : tripleColorEncode 2 1 1 = 3 := rfl
@[simp] lemma tripleColorEncode_221 : tripleColorEncode 2 2 1 = 4 := rfl
@[simp] lemma tripleColorEncode_222 : tripleColorEncode 2 2 2 = 5 := rfl
@[simp] lemma tripleColorEncode_121 : tripleColorEncode 1 2 1 = 6 := rfl
@[simp] lemma tripleColorEncode_212 : tripleColorEncode 2 1 2 = 7 := rfl

/-- Canonical inverse of `tripleColorEncode` on `{1, 2}^3`, decoding `Fin 8` color labels into
the three nonzero `Fin 3` coordinates `(v(i, j) k, v(i, k) j, v(j, k) i)`. -/
def tripleColorDecode (c : Fin 8) : Fin 3 × Fin 3 × Fin 3 :=
  match c with
  | 0 => (1, 1, 1)
  | 1 => (1, 1, 2)
  | 2 => (1, 2, 2)
  | 3 => (2, 1, 1)
  | 4 => (2, 2, 1)
  | 5 => (2, 2, 2)
  | 6 => (1, 2, 1)
  | 7 => (2, 1, 2)

/-- Definitional equality for `tripleColorDecode`. -/
lemma tripleColorDecode_def (c : Fin 8) :
    tripleColorDecode c =
      match c with
      | 0 => (1, 1, 1)
      | 1 => (1, 1, 2)
      | 2 => (1, 2, 2)
      | 3 => (2, 1, 1)
      | 4 => (2, 2, 1)
      | 5 => (2, 2, 2)
      | 6 => (1, 2, 1)
      | 7 => (2, 1, 2) := rfl

@[simp] lemma tripleColorDecode_0 : tripleColorDecode 0 = (1, 1, 1) := rfl
@[simp] lemma tripleColorDecode_1 : tripleColorDecode 1 = (1, 1, 2) := rfl
@[simp] lemma tripleColorDecode_2 : tripleColorDecode 2 = (1, 2, 2) := rfl
@[simp] lemma tripleColorDecode_3 : tripleColorDecode 3 = (2, 1, 1) := rfl
@[simp] lemma tripleColorDecode_4 : tripleColorDecode 4 = (2, 2, 1) := rfl
@[simp] lemma tripleColorDecode_5 : tripleColorDecode 5 = (2, 2, 2) := rfl
@[simp] lemma tripleColorDecode_6 : tripleColorDecode 6 = (1, 2, 1) := rfl
@[simp] lemma tripleColorDecode_7 : tripleColorDecode 7 = (2, 1, 2) := rfl

private lemma eq_tripleColorDecode_of_tripleColorEncode_eq {a b c : Fin 3} {col : Fin 8}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : tripleColorEncode a b c = col) :
    (a, b, c) = tripleColorDecode col := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases col <;>
    simp_all [tripleColorEncode, tripleColorDecode]

/-- Induced `8`-coloring on $3$-element subsets `{i < j < k} ⊆ Fin m` from an `I(m, m - 2)` set
`A`, sending `e` to `tripleColorEncode (v(i, j) k) (v(i, k) j) (v(j, k) i)`. -/
noncomputable def tripleColoring {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A) :
    {e : Finset (Fin m) // e.card = 3} → Fin 8 :=
  fun e ↦
    let emb := e.1.orderEmbOfFin e.2
    let i := emb 0
    let j := emb 1
    let k := emb 2
    let hij : i < j := emb.strictMono (by decide)
    let hik : i < k := emb.strictMono (by decide)
    let hjk : j < k := emb.strictMono (by decide)
    tripleColorEncode
      (missingPairVec hA hij k)
      (missingPairVec hA hik j)
      (missingPairVec hA hjk i)

/-- Definitional equality for `tripleColoring`. -/
lemma tripleColoring_def {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    (e : {e : Finset (Fin m) // e.card = 3}) :
    tripleColoring hA e =
      let emb := e.1.orderEmbOfFin e.2
      tripleColorEncode
        (missingPairVec hA (emb.strictMono (by decide : (0 : Fin 3) < 1)) (emb 2))
        (missingPairVec hA (emb.strictMono (by decide : (0 : Fin 3) < 2)) (emb 1))
        (missingPairVec hA (emb.strictMono (by decide : (1 : Fin 3) < 2)) (emb 0)) := rfl

private lemma orderEmbOfFin_three {m : ℕ} {i j k : Fin m} (hij : i < j) (hjk : j < k)
    {e : Finset (Fin m)} (he : e.card = 3) (he_eq : e = {i, j, k}) :
    e.orderEmbOfFin he 0 = i ∧
      e.orderEmbOfFin he 1 = j ∧
      e.orderEmbOfFin he 2 = k := by
  let emb := e.orderEmbOfFin he
  have h01' : (emb 0).1 < (emb 1).1 := emb.strictMono (by decide)
  have h12' : (emb 1).1 < (emb 2).1 := emb.strictMono (by decide)
  have hij' : i.1 < j.1 := hij
  have hjk' : j.1 < k.1 := hjk
  have hmem0 : emb 0 = i ∨ emb 0 = j ∨ emb 0 = k := by
    have h : emb 0 ∈ ({i, j, k} : Finset (Fin m)) := by
      rw [← he_eq]
      exact Finset.orderEmbOfFin_mem e he 0
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hmem1 : emb 1 = i ∨ emb 1 = j ∨ emb 1 = k := by
    have h : emb 1 ∈ ({i, j, k} : Finset (Fin m)) := by
      rw [← he_eq]
      exact Finset.orderEmbOfFin_mem e he 1
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hmem2 : emb 2 = i ∨ emb 2 = j ∨ emb 2 = k := by
    have h : emb 2 ∈ ({i, j, k} : Finset (Fin m)) := by
      rw [← he_eq]
      exact Finset.orderEmbOfFin_mem e he 2
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  rcases hmem0 with h0 | h0 | h0 <;> rcases hmem1 with h1 | h1 | h1 <;>
    rcases hmem2 with h2 | h2 | h2 <;>
    first | exact ⟨h0, h1, h2⟩ | (simp only [h0, h1, h2] at h01' h12'; omega)

/-- Explicit formula for `tripleColoring` on `{i, j, k}` when `i < j < k`. -/
lemma tripleColoring_apply {m : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m (m - 2) A)
    {i j k : Fin m} (hij : i < j) (hjk : j < k)
    (he : ({i, j, k} : Finset (Fin m)).card = 3) :
    tripleColoring hA ⟨{i, j, k}, he⟩ =
      tripleColorEncode
        (missingPairVec hA hij k)
        (missingPairVec hA (hij.trans hjk) j)
        (missingPairVec hA hjk i) := by
  obtain ⟨h0, h1, h2⟩ := orderEmbOfFin_three hij hjk he rfl
  rw [tripleColoring_def]
  dsimp only
  have hv01 : missingPairVec hA
      ((({i, j, k} : Finset (Fin m)).orderEmbOfFin he).strictMono (by decide : (0 : Fin 3) < 1))
      ((({i, j, k} : Finset (Fin m)).orderEmbOfFin he) 2) =
      missingPairVec hA hij k := by
    rw [missingPairVec_congr hA _ hij h0 h1, h2]
  have hv02 : missingPairVec hA
      ((({i, j, k} : Finset (Fin m)).orderEmbOfFin he).strictMono (by decide : (0 : Fin 3) < 2))
      ((({i, j, k} : Finset (Fin m)).orderEmbOfFin he) 1) =
      missingPairVec hA (hij.trans hjk) j := by
    rw [missingPairVec_congr hA _ (hij.trans hjk) h0 h2, h1]
  have hv12 : missingPairVec hA
      ((({i, j, k} : Finset (Fin m)).orderEmbOfFin he).strictMono (by decide : (1 : Fin 3) < 2))
      ((({i, j, k} : Finset (Fin m)).orderEmbOfFin he) 0) =
      missingPairVec hA hjk i := by
    rw [missingPairVec_congr hA _ hjk h1 h2, h0]
  rw [hv01, hv02, hv12]

private lemma card_triple_of_lt {m : ℕ} {i j k : Fin m} (hij : i < j) (hjk : j < k) :
    ({i, j, k} : Finset (Fin m)).card = 3 := by
  have hik : i < k := hij.trans hjk
  rw [Finset.card_insert_of_notMem, Finset.card_pair hjk.ne]
  simp [hij.ne, hik.ne]

private lemma tripleColoring_mono_coords {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsI m (m - 2) A) {c : Fin 8} {S : Finset (Fin m)}
    (hmono : Finset.IsUniformMono 3 (tripleColoring hA) c S)
    {i j k : Fin m} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i < j) (hjk : j < k) :
    (missingPairVec hA hij k, missingPairVec hA (hij.trans hjk) j, missingPairVec hA hjk i) =
      tripleColorDecode c := by
  have he : ({i, j, k} : Finset (Fin m)).card = 3 := card_triple_of_lt hij hjk
  have hsub : ({i, j, k} : Finset (Fin m)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcol := Finset.isUniformMono_iff.mp hmono {i, j, k} he hsub
  rw [tripleColoring_apply hA hij hjk he] at hcol
  have hk0 : missingPairVec hA hij k ≠ 0 :=
    missingPairVec_apply_ne hA hij (hij.trans hjk).ne' hjk.ne'
  have hj0 : missingPairVec hA (hij.trans hjk) j ≠ 0 :=
    missingPairVec_apply_ne hA (hij.trans hjk) hij.ne' hjk.ne
  have hi0 : missingPairVec hA hjk i ≠ 0 :=
    missingPairVec_apply_ne hA hjk hij.ne (hij.trans hjk).ne
  exact eq_tripleColorDecode_of_tripleColorEncode_eq hk0 hj0 hi0 hcol

end TripleColoring

/-! ### 3. Monochromatic Subset Bounds (Lemma 7) -/

section MonochromaticBounds

private lemma isClashCoord_zero_zero_zero : IsClashCoord 0 0 0 := by
  rw [isClashCoord_iff_cases]
  exact Or.inl ⟨rfl, rfl, rfl⟩

private lemma isClashCoord_of_ne_zero {a b c : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsClashCoord a b c := by
  rw [isClashCoord_iff_cases]
  exact Or.inr (Or.inl ⟨ha, hb, hc⟩)

private lemma isClashCoord_zero_same (x : Fin 3) : IsClashCoord 0 x x := by
  rw [isClashCoord_iff_cases]
  by_cases hx : x = 0
  · exact Or.inl ⟨rfl, hx, hx⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hx, rfl⟩))

private lemma isClashCoord_same_zero_same (x : Fin 3) : IsClashCoord x 0 x := by
  rw [isClashCoord_iff_cases]
  by_cases hx : x = 0
  · exact Or.inl ⟨hx, rfl, hx⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx, rfl⟩)))

private lemma isClashCoord_same_same_zero (x : Fin 3) : IsClashCoord x x 0 := by
  rw [isClashCoord_iff_cases]
  by_cases hx : x = 0
  · exact Or.inl ⟨hx, hx, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx, rfl⟩)))

/-- On any `3`-uniform monochromatic subset `S` of color `col` satisfying
`(tripleColorDecode col).1 = (tripleColorDecode col).2.1`, the left-anchored triple
`(v(a, b), v(a, c), v(a, d))` for `a < b < c < d` in `S` forms a three-element clash. -/
theorem isThreeClash_left_anchor {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsI m (m - 2) A) {col : Fin 8} {S : Finset (Fin m)}
    (hmono : Finset.IsUniformMono 3 (tripleColoring hA) col S)
    (hpq : (tripleColorDecode col).1 = (tripleColorDecode col).2.1)
    {a b c d : Fin m} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    IsThreeClash
      (missingPairVec hA hab)
      (missingPairVec hA (hab.trans hbc))
      (missingPairVec hA (hab.trans (hbc.trans hcd))) := by
  have hac : a < c := hab.trans hbc
  have had : a < d := hac.trans hcd
  have hbc_d : b < d := hbc.trans hcd
  have h123 := tripleColoring_mono_coords hA hmono ha hb hc hab hbc
  have h124 := tripleColoring_mono_coords hA hmono ha hb hd hab hbc_d
  have h134 := tripleColoring_mono_coords hA hmono ha hc hd hac hcd
  have hv12c : missingPairVec hA hab c = (tripleColorDecode col).1 := congrArg Prod.fst h123
  have hv12d : missingPairVec hA hab d = (tripleColorDecode col).1 := congrArg Prod.fst h124
  have hv13b : missingPairVec hA hac b = (tripleColorDecode col).2.1 :=
    congrArg (fun p ↦ p.2.1) h123
  have hv13d : missingPairVec hA hac d = (tripleColorDecode col).1 := congrArg Prod.fst h134
  have hv14b : missingPairVec hA had b = (tripleColorDecode col).2.1 :=
    congrArg (fun p ↦ p.2.1) h124
  have hv14c : missingPairVec hA had c = (tripleColorDecode col).2.1 :=
    congrArg (fun p ↦ p.2.1) h134
  rw [isThreeClash_iff]
  refine ⟨
    missingPairVec_ne_of_pair_ne hA hab hac (by simp [hbc.ne]),
    missingPairVec_ne_of_pair_ne hA hab had (by simp [(hbc.trans hcd).ne]),
    missingPairVec_ne_of_pair_ne hA hac had (by simp [hcd.ne]),
    fun x ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa
    simp [isClashCoord_zero_zero_zero]
  by_cases hxb : x = b
  · subst hxb
    rw [missingPairVec_apply_right, hv13b, hv14b]
    exact isClashCoord_zero_same _
  by_cases hxc : x = c
  · subst hxc
    rw [hv12c, missingPairVec_apply_right, hv14c, hpq]
    exact isClashCoord_same_zero_same _
  by_cases hxd : x = d
  · subst hxd
    rw [hv12d, hv13d, missingPairVec_apply_right]
    exact isClashCoord_same_same_zero _
  exact isClashCoord_of_ne_zero
    (missingPairVec_apply_ne hA hab hxa hxb)
    (missingPairVec_apply_ne hA hac hxa hxc)
    (missingPairVec_apply_ne hA had hxa hxd)

/-- On any `3`-uniform monochromatic subset `S` of color `col` satisfying
`(tripleColorDecode col).2.1 = (tripleColorDecode col).2.2`, the right-anchored triple
`(v(a, d), v(b, d), v(c, d))` for `a < b < c < d` in `S` forms a three-element clash. -/
theorem isThreeClash_right_anchor {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsI m (m - 2) A) {col : Fin 8} {S : Finset (Fin m)}
    (hmono : Finset.IsUniformMono 3 (tripleColoring hA) col S)
    (hqr : (tripleColorDecode col).2.1 = (tripleColorDecode col).2.2)
    {a b c d : Fin m} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    IsThreeClash
      (missingPairVec hA ((hab.trans hbc).trans hcd))
      (missingPairVec hA (hbc.trans hcd))
      (missingPairVec hA hcd) := by
  have hac : a < c := hab.trans hbc
  have had : a < d := hac.trans hcd
  have hbd : b < d := hbc.trans hcd
  have h124 := tripleColoring_mono_coords hA hmono ha hb hd hab hbd
  have h134 := tripleColoring_mono_coords hA hmono ha hc hd hac hcd
  have h234 := tripleColoring_mono_coords hA hmono hb hc hd hbc hcd
  have hv14b : missingPairVec hA had b = (tripleColorDecode col).2.1 :=
    congrArg (fun p ↦ p.2.1) h124
  have hv14c : missingPairVec hA had c = (tripleColorDecode col).2.1 :=
    congrArg (fun p ↦ p.2.1) h134
  have hv24a : missingPairVec hA hbd a = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) h124
  have hv24c : missingPairVec hA hbd c = (tripleColorDecode col).2.1 :=
    congrArg (fun p ↦ p.2.1) h234
  have hv34a : missingPairVec hA hcd a = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) h134
  have hv34b : missingPairVec hA hcd b = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) h234
  rw [isThreeClash_iff]
  refine ⟨
    missingPairVec_ne_of_pair_ne hA had hbd (by simp [hab.ne]),
    missingPairVec_ne_of_pair_ne hA had hcd (by simp [hac.ne]),
    missingPairVec_ne_of_pair_ne hA hbd hcd (by simp [hbc.ne]),
    fun x ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa
    rw [missingPairVec_apply_left, hv24a, hv34a]
    exact isClashCoord_zero_same _
  by_cases hxb : x = b
  · subst hxb
    rw [hv14b, missingPairVec_apply_left, hv34b, hqr]
    exact isClashCoord_same_zero_same _
  by_cases hxc : x = c
  · subst hxc
    rw [hv14c, hv24c, missingPairVec_apply_left]
    exact isClashCoord_same_same_zero _
  by_cases hxd : x = d
  · subst hxd
    simp [isClashCoord_zero_zero_zero]
  exact isClashCoord_of_ne_zero
    (missingPairVec_apply_ne hA had hxa hxd)
    (missingPairVec_apply_ne hA hbd hxb hxd)
    (missingPairVec_apply_ne hA hcd hxc hxd)

private lemma isThreeClash_disjoint_pairs {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsI m (m - 2) A) {col : Fin 8} {S : Finset (Fin m)}
    (hmono : Finset.IsUniformMono 3 (tripleColoring hA) col S)
    (hpr : (tripleColorDecode col).1 = (tripleColorDecode col).2.2)
    {a₀ a₁ a₂ a₃ a₄ a₅ : Fin m}
    (h₀ : a₀ ∈ S) (h₁ : a₁ ∈ S) (h₂ : a₂ ∈ S)
    (h₃ : a₃ ∈ S) (h₄ : a₄ ∈ S) (h₅ : a₅ ∈ S)
    (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄) (h45 : a₄ < a₅) :
    IsThreeClash
      (missingPairVec hA h01)
      (missingPairVec hA h23)
      (missingPairVec hA h45) := by
  have h13 : a₁ < a₃ := h12.trans h23
  have h14 : a₁ < a₄ := h13.trans h34
  have h15 : a₁ < a₅ := h14.trans h45
  have h02 : a₀ < a₂ := h01.trans h12
  have h03 : a₀ < a₃ := h02.trans h23
  have h04 : a₀ < a₄ := h03.trans h34
  have h05 : a₀ < a₅ := h04.trans h45
  have h24 : a₂ < a₄ := h23.trans h34
  have h25 : a₂ < a₅ := h24.trans h45
  have h35 : a₃ < a₅ := h34.trans h45
  have hv01_2 : missingPairVec hA h01 a₂ = (tripleColorDecode col).1 :=
    congrArg Prod.fst (tripleColoring_mono_coords hA hmono h₀ h₁ h₂ h01 h12)
  have hv01_3 : missingPairVec hA h01 a₃ = (tripleColorDecode col).1 :=
    congrArg Prod.fst (tripleColoring_mono_coords hA hmono h₀ h₁ h₃ h01 h13)
  have hv01_4 : missingPairVec hA h01 a₄ = (tripleColorDecode col).1 :=
    congrArg Prod.fst (tripleColoring_mono_coords hA hmono h₀ h₁ h₄ h01 h14)
  have hv01_5 : missingPairVec hA h01 a₅ = (tripleColorDecode col).1 :=
    congrArg Prod.fst (tripleColoring_mono_coords hA hmono h₀ h₁ h₅ h01 h15)
  have hv23_0 : missingPairVec hA h23 a₀ = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) (tripleColoring_mono_coords hA hmono h₀ h₂ h₃ h02 h23)
  have hv23_1 : missingPairVec hA h23 a₁ = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) (tripleColoring_mono_coords hA hmono h₁ h₂ h₃ h12 h23)
  have hv23_4 : missingPairVec hA h23 a₄ = (tripleColorDecode col).1 :=
    congrArg Prod.fst (tripleColoring_mono_coords hA hmono h₂ h₃ h₄ h23 h34)
  have hv23_5 : missingPairVec hA h23 a₅ = (tripleColorDecode col).1 :=
    congrArg Prod.fst (tripleColoring_mono_coords hA hmono h₂ h₃ h₅ h23 h35)
  have hv45_0 : missingPairVec hA h45 a₀ = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) (tripleColoring_mono_coords hA hmono h₀ h₄ h₅ h04 h45)
  have hv45_1 : missingPairVec hA h45 a₁ = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) (tripleColoring_mono_coords hA hmono h₁ h₄ h₅ h14 h45)
  have hv45_2 : missingPairVec hA h45 a₂ = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) (tripleColoring_mono_coords hA hmono h₂ h₄ h₅ h24 h45)
  have hv45_3 : missingPairVec hA h45 a₃ = (tripleColorDecode col).2.2 :=
    congrArg (fun p ↦ p.2.2) (tripleColoring_mono_coords hA hmono h₃ h₄ h₅ h34 h45)
  rw [isThreeClash_iff]
  refine ⟨
    missingPairVec_ne_of_pair_ne hA h01 h23 (by simp [h02.ne]),
    missingPairVec_ne_of_pair_ne hA h01 h45 (by simp [h04.ne]),
    missingPairVec_ne_of_pair_ne hA h23 h45 (by simp [h24.ne]),
    fun x ↦ ?_⟩
  by_cases hx0 : x = a₀
  · subst hx0
    rw [missingPairVec_apply_left, hv23_0, hv45_0]
    exact isClashCoord_zero_same _
  by_cases hx1 : x = a₁
  · subst hx1
    rw [missingPairVec_apply_right, hv23_1, hv45_1]
    exact isClashCoord_zero_same _
  by_cases hx2 : x = a₂
  · subst hx2
    rw [hv01_2, missingPairVec_apply_left, hv45_2, hpr]
    exact isClashCoord_same_zero_same _
  by_cases hx3 : x = a₃
  · subst hx3
    rw [hv01_3, missingPairVec_apply_right, hv45_3, hpr]
    exact isClashCoord_same_zero_same _
  by_cases hx4 : x = a₄
  · subst hx4
    rw [hv01_4, hv23_4, missingPairVec_apply_left]
    exact isClashCoord_same_same_zero _
  by_cases hx5 : x = a₅
  · subst hx5
    rw [hv01_5, hv23_5, missingPairVec_apply_right]
    exact isClashCoord_same_same_zero _
  exact isClashCoord_of_ne_zero
    (missingPairVec_apply_ne hA h01 hx0 hx1)
    (missingPairVec_apply_ne hA h23 hx2 hx3)
    (missingPairVec_apply_ne hA h45 hx4 hx5)

private lemma first_six_eq_pairs {c : Fin 8} (hc : c.1 < 6) :
    (tripleColorDecode c).1 = (tripleColorDecode c).2.1 ∨
      (tripleColorDecode c).2.1 = (tripleColorDecode c).2.2 := by
  fin_cases c <;> simp [tripleColorDecode] at hc ⊢

private lemma last_two_eq_ends {c : Fin 8} (hc : 6 ≤ c.1) :
    (tripleColorDecode c).1 = (tripleColorDecode c).2.2 := by
  fin_cases c <;> simp [tripleColorDecode] at hc ⊢

/-- Any subset `S ⊆ Fin m` that is `3`-uniform monochromatic of color `c` with `c.1 < 6` under
`tripleColoring hA.1` has cardinality at most `3`. -/
theorem card_le_three_of_isUniformMono {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsIAdmissible m (m - 2) A) {c : Fin 8} {S : Finset (Fin m)}
    (hmono : Finset.IsUniformMono 3 (tripleColoring hA.1) c S) (hc : c.1 < 6) :
    S.card ≤ 3 := by
  by_contra hlt
  have h4 : 4 ≤ S.card := Nat.lt_of_not_ge hlt
  let emb := S.orderEmbOfFin rfl
  let a := emb ⟨0, by omega⟩
  let b := emb ⟨1, by omega⟩
  let c' := emb ⟨2, by omega⟩
  let d := emb ⟨3, by omega⟩
  have ha : a ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have hb : b ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have hc' : c' ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have hd : d ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have hab : a < b := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hbc : b < c' := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hcd : c' < d := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hno := (isIAdmissible_iff_no_threeClash hA.1).mp hA
  rcases first_six_eq_pairs hc with hpq | hqr
  · exact hno _ (missingPairVec_mem hA.1 hab) _ (missingPairVec_mem hA.1 (hab.trans hbc))
      _ (missingPairVec_mem hA.1 (hab.trans (hbc.trans hcd)))
      (isThreeClash_left_anchor hA.1 hmono hpq ha hb hc' hd hab hbc hcd)
  · exact hno _ (missingPairVec_mem hA.1 ((hab.trans hbc).trans hcd))
      _ (missingPairVec_mem hA.1 (hbc.trans hcd)) _ (missingPairVec_mem hA.1 hcd)
      (isThreeClash_right_anchor hA.1 hmono hqr ha hb hc' hd hab hbc hcd)

/-- Any subset `S ⊆ Fin m` that is `3`-uniform monochromatic of color `c` with `6 ≤ c.1` under
`tripleColoring hA.1` has cardinality at most `5`. -/
theorem card_le_five_of_isUniformMono {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsIAdmissible m (m - 2) A) {c : Fin 8} {S : Finset (Fin m)}
    (hmono : Finset.IsUniformMono 3 (tripleColoring hA.1) c S) (hc : 6 ≤ c.1) :
    S.card ≤ 5 := by
  by_contra hlt
  have h6 : 6 ≤ S.card := Nat.lt_of_not_ge hlt
  let emb := S.orderEmbOfFin rfl
  let a₀ := emb ⟨0, by omega⟩
  let a₁ := emb ⟨1, by omega⟩
  let a₂ := emb ⟨2, by omega⟩
  let a₃ := emb ⟨3, by omega⟩
  let a₄ := emb ⟨4, by omega⟩
  let a₅ := emb ⟨5, by omega⟩
  have h₀ : a₀ ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have h₁ : a₁ ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have h₂ : a₂ ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have h₃ : a₃ ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have h₄ : a₄ ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have h₅ : a₅ ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have h01 : a₀ < a₁ := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : a₁ < a₂ := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h23 : a₂ < a₃ := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h34 : a₃ < a₄ := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h45 : a₄ < a₅ := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hno := (isIAdmissible_iff_no_threeClash hA.1).mp hA
  exact hno _ (missingPairVec_mem hA.1 h01) _ (missingPairVec_mem hA.1 h23)
    _ (missingPairVec_mem hA.1 h45)
    (isThreeClash_disjoint_pairs hA.1 hmono (last_two_eq_ends hc)
      h₀ h₁ h₂ h₃ h₄ h₅ h01 h12 h23 h34 h45)

/-- If `tripleColoring hA.1` is constant of color `c` with `c.1 < 6`, then `m ≤ 3`. -/
theorem le_three_of_const_tripleColoring {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsIAdmissible m (m - 2) A) {c : Fin 8}
    (hconst : ∀ e : {e : Finset (Fin m) // e.card = 3}, tripleColoring hA.1 e = c)
    (hc : c.1 < 6) :
    m ≤ 3 := by
  have hmono : Finset.IsUniformMono 3 (tripleColoring hA.1) c Finset.univ :=
    Finset.isUniformMono_iff.mpr fun e he _ ↦ hconst ⟨e, he⟩
  simpa using card_le_three_of_isUniformMono hA hmono hc

/-- If `tripleColoring hA.1` is constant of color `c` with `6 ≤ c.1`, then `m ≤ 5`. -/
theorem le_five_of_const_tripleColoring {m : ℕ} {A : Finset (Fin m → Fin 3)}
    (hA : IsIAdmissible m (m - 2) A) {c : Fin 8}
    (hconst : ∀ e : {e : Finset (Fin m) // e.card = 3}, tripleColoring hA.1 e = c)
    (hc : 6 ≤ c.1) :
    m ≤ 5 := by
  have hmono : Finset.IsUniformMono 3 (tripleColoring hA.1) c Finset.univ :=
    Finset.isUniformMono_iff.mpr fun e he _ ↦ hconst ⟨e, he⟩
  simpa using card_le_five_of_isUniformMono hA hmono hc

end MonochromaticBounds

/-! ### 4. Ramsey Nonexistence Bound (Corollary 8) -/

section RamseyBound

/-- Hypergraph Ramsey threshold `R^{(3)}(4, 4, 4, 4, 4, 4, 6, 6)` bounding the parameter `m` for
which an `I(m, m - 2)` admissible set can exist. -/
noncomputable def ramseyThreeTripleBound : ℕ :=
  Finset.hypergraphRamsey 3 ![4, 4, 4, 4, 4, 4, 6, 6]

/-- Definitional equality for `ramseyThreeTripleBound`. -/
lemma ramseyThreeTripleBound_def :
    ramseyThreeTripleBound = Finset.hypergraphRamsey 3 ![4, 4, 4, 4, 4, 4, 6, 6] := rfl

/-- The Ramsey threshold `ramseyThreeTripleBound` is at least `4`, so `2 ≤ m` holds whenever
`ramseyThreeTripleBound ≤ m`. -/
theorem four_le_ramseyThreeTripleBound : 4 ≤ ramseyThreeTripleBound := by
  obtain ⟨i, hi⟩ := Finset.exists_le_of_isHypergraphRamsey
    (Finset.isHypergraphRamsey_hypergraphRamsey 3 ![4, 4, 4, 4, 4, 4, 6, 6])
  have h4 : 4 ≤ (![4, 4, 4, 4, 4, 4, 6, 6] : Fin 8 → ℕ) i := by
    fin_cases i <;> decide
  exact h4.trans hi

/-- For every `m ≥ R^{(3)}(4, 4, 4, 4, 4, 4, 6, 6)`, no `I(m, m - 2)` admissible set exists. -/
theorem no_isIAdmissible_sub_two_of_le_hypergraphRamsey {m : ℕ}
    (hm : ramseyThreeTripleBound ≤ m) :
    ¬ ∃ A : Finset (Fin m → Fin 3), IsIAdmissible m (m - 2) A := by
  rintro ⟨A, hA⟩
  have hR : Finset.IsHypergraphRamsey 3 (Fin m) ![4, 4, 4, 4, 4, 4, 6, 6] :=
    Finset.hypergraphRamsey_le_iff.mp hm
  obtain ⟨c, S, hScard, hSmono⟩ :=
    Finset.isHypergraphRamsey_iff.mp hR (tripleColoring hA.1)
  by_cases hc : c.1 < 6
  · have hle := card_le_three_of_isUniformMono hA hSmono hc
    have hval : (![4, 4, 4, 4, 4, 4, 6, 6] : Fin 8 → ℕ) c = 4 := by
      fin_cases c <;> simp_all
    omega
  · have hc6 : 6 ≤ c.1 := Nat.le_of_not_lt hc
    have hle := card_le_five_of_isUniformMono hA hSmono hc6
    have hval : (![4, 4, 4, 4, 4, 4, 6, 6] : Fin 8 → ℕ) c = 6 := by
      fin_cases c <;> simp_all
    omega

end RamseyBound

/-! ### 5. Sharpness and Non-Vacuity Witness for `m = 3` -/

section NonVacuity

/-- Explicit `I(3, 1)` admissible set of weight-`1` vectors of type `1`. -/
def exI31 : Finset (Fin 3 → Fin 3) :=
  {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}

/-- Definitional equality for `exI31`. -/
lemma exI31_def : exI31 = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := rfl

private lemma vecSupp_100 : vecSupp ![1, 0, 0] = {0} := by
  ext i; fin_cases i <;> decide

private lemma vecSupp_010 : vecSupp ![0, 1, 0] = {1} := by
  ext i; fin_cases i <;> decide

private lemma vecSupp_001 : vecSupp ![0, 0, 1] = {2} := by
  ext i; fin_cases i <;> decide

/-- `exI31` is a genuine `I(3, 3 - 2)` admissible set. -/
theorem isIAdmissible_exI31 : IsIAdmissible 3 (3 - 2) exI31 := by
  have hI : IsI 3 (3 - 2) exI31 := by
    rw [isI_iff]
    constructor
    · intro v hv
      simp only [exI31, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rw [vecSupp_100]; decide
      · rw [vecSupp_010]; decide
      · rw [vecSupp_001]; decide
    · intro S hS
      have hsub : S ∈ (Finset.univ.powersetCard 1 : Finset (Finset (Fin 3))) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
      have huniv : (Finset.univ.powersetCard 1 : Finset (Finset (Fin 3))) =
          {{0}, {1}, {2}} := by decide
      rw [huniv] at hsub
      have uniq : ∀ x ∈ exI31, S = vecSupp x → ∃! v, v ∈ exI31 ∧ vecSupp v = S := by
        rintro x hx rfl
        refine ⟨x, ⟨hx, rfl⟩, fun u ⟨hu, huS⟩ ↦ ?_⟩
        simp only [exI31, Finset.mem_insert, Finset.mem_singleton] at hx hu
        rcases hx with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> try rfl
        all_goals
          try rw [vecSupp_100] at huS
          try rw [vecSupp_010] at huS
          try rw [vecSupp_001] at huS
          exact absurd huS (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with rfl | rfl | rfl
      · exact uniq ![1, 0, 0] (by simp [exI31]) vecSupp_100.symm
      · exact uniq ![0, 1, 0] (by simp [exI31]) vecSupp_010.symm
      · exact uniq ![0, 0, 1] (by simp [exI31]) vecSupp_001.symm
  rw [isIAdmissible_iff_no_threeClash hI]
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ hc
  simp only [exI31, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂ hv₃
  rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl <;>
    rcases hv₃ with rfl | rfl | rfl <;>
    simp only [isThreeClash_iff] at hc <;>
    first
    | exact hc.1 rfl
    | exact hc.2.1 rfl
    | exact hc.2.2.1 rfl
    | exact (by decide : ¬ ∀ i : Fin 3, IsClashCoord _ _ _) hc.2.2.2

/-- On `exI31`, the induced `tripleColoring` is identically color `0` (`111`), achieving equality
`m = 3` in `le_three_of_const_tripleColoring`. -/
theorem tripleColoring_exI31 :
    ∀ e : {e : Finset (Fin 3) // e.card = 3},
      tripleColoring isIAdmissible_exI31.1 e = 0 := by
  intro ⟨e, he⟩
  have huniv : e = ({0, 1, 2} : Finset (Fin 3)) := by
    have hsub : e = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ e) (by simp [he])
    rw [hsub]
    decide
  subst huniv
  rw [tripleColoring_apply isIAdmissible_exI31.1 (by decide : (0 : Fin 3) < 1)
    (by decide : (1 : Fin 3) < 2) he]
  have h01 : missingPairVec isIAdmissible_exI31.1 (by decide : (0 : Fin 3) < 1) = ![0, 0, 1] := by
    refine (eq_vecOfSupp isIAdmissible_exI31.1 (card_complPair (by decide : (0 : Fin 3) ≠ 1))
      (by simp [exI31]) ?_).symm
    rw [vecSupp_001]
    decide
  have h02 : missingPairVec isIAdmissible_exI31.1 (by decide : (0 : Fin 3) < 2) = ![0, 1, 0] := by
    refine (eq_vecOfSupp isIAdmissible_exI31.1 (card_complPair (by decide : (0 : Fin 3) ≠ 2))
      (by simp [exI31]) ?_).symm
    rw [vecSupp_010]
    decide
  have h12 : missingPairVec isIAdmissible_exI31.1 (by decide : (1 : Fin 3) < 2) = ![1, 0, 0] := by
    refine (eq_vecOfSupp isIAdmissible_exI31.1 (card_complPair (by decide : (1 : Fin 3) ≠ 2))
      (by simp [exI31]) ?_).symm
    rw [vecSupp_100]
    decide
  rw [h01, h02, h12]
  decide

end NonVacuity

/-! ### 6. Counterexample to the `112` Proof Step in Lemma 7 -/

section SourceErrataWitness

/-- Indexed family of the six vectors forming `exI42Color112`. -/
def exI42Color112Vec (i : Fin 6) : Fin 4 → Fin 3 :=
  match i with
  | 0 => ![0, 0, 1, 1]
  | 1 => ![0, 1, 0, 1]
  | 2 => ![0, 1, 1, 0]
  | 3 => ![2, 0, 0, 1]
  | 4 => ![2, 0, 1, 0]
  | 5 => ![2, 2, 0, 0]

/-- Definitional equality for `exI42Color112Vec`. -/
lemma exI42Color112Vec_def (i : Fin 6) :
    exI42Color112Vec i =
      match i with
      | 0 => ![0, 0, 1, 1]
      | 1 => ![0, 1, 0, 1]
      | 2 => ![0, 1, 1, 0]
      | 3 => ![2, 0, 0, 1]
      | 4 => ![2, 0, 1, 0]
      | 5 => ![2, 2, 0, 0] := rfl

/-- Explicit `I(4, 2)` set whose induced `tripleColoring` is identically colour `1` (`112`),
witnessing that `{v(1, 4), v(2, 4), v(3, 4)}` (here `{v(0, 3), v(1, 3), v(2, 3)}`) need not
clash even when every triple has colour `112`. -/
def exI42Color112 : Finset (Fin 4 → Fin 3) :=
  Finset.univ.image exI42Color112Vec

/-- Definitional equality for `exI42Color112`. -/
lemma exI42Color112_def : exI42Color112 = Finset.univ.image exI42Color112Vec := rfl

private lemma vecSupp_exI42Color112Vec_card (i : Fin 6) :
    (vecSupp (exI42Color112Vec i)).card = 2 := by
  fin_cases i <;> decide

private lemma vecSupp_exI42Color112Vec_inj :
    Function.Injective (fun i : Fin 6 ↦ vecSupp (exI42Color112Vec i)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- `exI42Color112` is a genuine `I(4, 4 - 2)` set. -/
theorem isI_exI42Color112 : IsI 4 (4 - 2) exI42Color112 := by
  rw [isI_iff]
  constructor
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact vecSupp_exI42Color112Vec_card i
  · intro S hS
    let suppMap : Fin 6 → Finset (Fin 4) := fun i ↦ vecSupp (exI42Color112Vec i)
    have himg_sub : Finset.univ.image suppMap ⊆ Finset.univ.powersetCard 2 := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨i, _, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, vecSupp_exI42Color112Vec_card i⟩
    have himg_card : (Finset.univ.image suppMap).card = 6 := by
      rw [Finset.card_image_of_injective _ vecSupp_exI42Color112Vec_inj, Finset.card_univ,
        Fintype.card_fin]
    have hpow_card : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))).card = 6 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    have heq_img : Finset.univ.image suppMap = Finset.univ.powersetCard 2 :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hpow_card])
    have hSin : S ∈ Finset.univ.image suppMap := by
      rw [heq_img]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hSin
    refine ⟨exI42Color112Vec i,
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩, ?_⟩
    rintro u ⟨huA, huS⟩
    rcases Finset.mem_image.mp huA with ⟨j, _, rfl⟩
    have hij : j = i := vecSupp_exI42Color112Vec_inj (huS.trans hi.symm)
    rw [hij]

private lemma missingPairVec_exI42_eq {i j : Fin 4} (hij : i < j) {k : Fin 6}
    (hk : vecSupp (exI42Color112Vec k) = complPair i j) :
    missingPairVec isI_exI42Color112 hij = exI42Color112Vec k :=
  (eq_vecOfSupp isI_exI42Color112 (card_complPair hij.ne)
    (Finset.mem_image_of_mem _ (Finset.mem_univ k)) hk).symm

/-- Every `3`-element subset of `Fin 4` receives colour `1` (`112`) under `tripleColoring` on
`exI42Color112`. -/
theorem tripleColoring_exI42Color112 :
    ∀ e : {e : Finset (Fin 4) // e.card = 3},
      tripleColoring isI_exI42Color112 e = 1 := by
  intro ⟨e, he⟩
  have hsub : e ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 4))) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩
  have huniv : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 4))) =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  rw [huniv] at hsub
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
  have h01 := missingPairVec_exI42_eq (by decide : (0 : Fin 4) < 1) (k := 0) (by decide)
  have h02 := missingPairVec_exI42_eq (by decide : (0 : Fin 4) < 2) (k := 1) (by decide)
  have h03 := missingPairVec_exI42_eq (by decide : (0 : Fin 4) < 3) (k := 2) (by decide)
  have h12 := missingPairVec_exI42_eq (by decide : (1 : Fin 4) < 2) (k := 3) (by decide)
  have h13 := missingPairVec_exI42_eq (by decide : (1 : Fin 4) < 3) (k := 4) (by decide)
  have h23 := missingPairVec_exI42_eq (by decide : (2 : Fin 4) < 3) (k := 5) (by decide)
  rcases hsub with rfl | rfl | rfl | rfl
  · rw [tripleColoring_apply isI_exI42Color112 (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2) he, h01, h02, h12]; decide
  · rw [tripleColoring_apply isI_exI42Color112 (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 3) he, h01, h03, h13]; decide
  · rw [tripleColoring_apply isI_exI42Color112 (by decide : (0 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3) he, h02, h03, h23]; decide
  · rw [tripleColoring_apply isI_exI42Color112 (by decide : (1 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3) he, h12, h13, h23]; decide

/-- Counterexample witnessing that for the constant-`112` `I(4, 2)` set `exI42Color112`, the
right-anchored triple `(v(0, 3), v(1, 3), v(2, 3))` (1-indexed `v(1, 4), v(2, 4), v(3, 4)`)
does not form a three-element clash (`coordinate 1` takes values `1, 0, 2`). -/
theorem not_isThreeClash_exI42Color112_right_anchor :
    ¬ IsThreeClash
      (missingPairVec isI_exI42Color112 (by decide : (0 : Fin 4) < 3))
      (missingPairVec isI_exI42Color112 (by decide : (1 : Fin 4) < 3))
      (missingPairVec isI_exI42Color112 (by decide : (2 : Fin 4) < 3)) := by
  rw [missingPairVec_exI42_eq (by decide : (0 : Fin 4) < 3) (k := 2) (by decide),
    missingPairVec_exI42_eq (by decide : (1 : Fin 4) < 3) (k := 4) (by decide),
    missingPairVec_exI42_eq (by decide : (2 : Fin 4) < 3) (k := 5) (by decide)]
  intro hc
  exact (by decide : ¬ IsClashCoord (exI42Color112Vec 2 1) (exI42Color112Vec 4 1)
    (exI42Color112Vec 5 1)) (hc.2.2.2 1)

/-- In contrast, the left-anchored triple `(v(0, 1), v(0, 2), v(0, 3))` (1-indexed
`v(1, 2), v(1, 3), v(1, 4)`) in `exI42Color112` does form a three-element clash. -/
theorem isThreeClash_exI42Color112_left_anchor :
    IsThreeClash
      (missingPairVec isI_exI42Color112 (by decide : (0 : Fin 4) < 1))
      (missingPairVec isI_exI42Color112 (by decide : (0 : Fin 4) < 2))
      (missingPairVec isI_exI42Color112 (by decide : (0 : Fin 4) < 3)) := by
  rw [missingPairVec_exI42_eq (by decide : (0 : Fin 4) < 1) (k := 0) (by decide),
    missingPairVec_exI42_eq (by decide : (0 : Fin 4) < 2) (k := 1) (by decide),
    missingPairVec_exI42_eq (by decide : (0 : Fin 4) < 3) (k := 2) (by decide)]
  refine ⟨by decide, by decide, by decide, fun i ↦ ?_⟩
  fin_cases i <;> decide

end SourceErrataWitness

end Papers.arxiv_2403_00478
