module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17833.ActionRanks

/-!
# Codimension-$k$ Diagonal, Row, and Column Nilpotent Regular Subalgebras

This module formalizes Section 4.4 (`Some More General Results`) of `arXiv:2406.17833`, studying
the three families of purely nilpotent upper-triangular regular subalgebras of
$\mathfrak{sl}(n, \mathbb C)$ obtained by removing $k$ root vectors from the maximal nilpotent
subalgebra:

* diagonal algebras `diagAlgK n k i` ($D_i$), omitting $E_{i,i+1}, \dots, E_{i+k-1,i+k}$;
* row algebras `rowAlgK n k i` ($R_i$), omitting $E_{i,i+1}, \dots, E_{i,i+k}$;
* column algebras `colAlgK n k i` ($C_i$), omitting $E_{i,i+k}, \dots, E_{i+k-1,i+k}$.

We establish their transitivity and dimensions, prove the explicit $(k+1)$-cycle conjugacy
$C_i \sim R_i$ for all $k$ (and $D_i \sim R_i \sim C_i$ for $k = 2$), prove all six column- and
row-action lower-central-series rank lemmas, determine the exact commutator supports and uniform
commutator dimension gap $\dim [R_i, R_i] = \dim [D_i, D_i] + (k - 2)$ for $k \ge 2$, and deduce
the complete conjugacy classification for $k = 1$, $k = 2$, and $k \ge 3$.

## Main declarations

* `diagPairsK`, `rowPairsK`, `colPairsK`, `diagAlgK`, `rowAlgK`, `colAlgK`: the three
  codimension-$k$ nilpotent families and their exact dimensions.
* `cyclePermK`, `isSLConjugate_colAlgK_rowAlgK`, `isSLConjugate_diagAlgK_rowAlgK_two`,
  `isSLConjugate_diagAlgK_colAlgK_two`: explicit signed-permutation conjugacies.
* `colRank_lcsTerm_diagAlgK_high`, `colRank_lcsTerm_diagAlgK_low`,
  `rowRank_lcsTerm_diagAlgK_low`, `rowRank_lcsTerm_diagAlgK_high` (and matching `rowAlgK` and
  `colAlgK` theorems): the six column- and row-action lemmas.
* `superUpperPairs`, `not_mem_supportMul_diagPairsK_iff`, `not_mem_supportMul_rowPairsK_iff`,
  `not_mem_supportMul_colPairsK_iff`, `card_sdiff_supportMul_diagPairsK`,
  `card_sdiff_supportMul_rowPairsK`: exact commutator supports and codimensions in $\mathcal E$.
* `finrank_commutatorSub_rowAlgK_eq_add`, `finrank_commutatorSub_colAlgK_eq_rowAlgK`: uniform
  commutator dimension gap $\dim [R_i, R_i] = \dim [C_i, C_i] = \dim [D_i, D_i] + (k - 2)$.
* `isSLConjugate_diagAlgK_iff`, `isSLConjugate_rowAlgK_iff`, `isSLConjugate_colAlgK_iff`,
  `codimK_classification_eq_one`, `codimK_classification_eq_two`, `codimK_classification_gt_two`:
  complete conjugacy classification.

## Source correspondence

Corresponds to Section 4.4 (Lemmas `action of d_i on column vectors`, `action of d_i on row
vectors`, `action of r_j on column vectors`, `action of r_j on row vectors`, `action of c_m on
column vectors`, `action of c_m on row vectors`, the commutator formulas, and Theorem
`classification of d_i, r_j, and C_m`) of `arXiv:2406.17833`.

## Formalization notes

1. In Lemma `action of c_m on row vectors` of `arXiv:2406.17833`, the statement prints `$p < n$`
   and `$(\mathbb C^n)(C_m)^p$` twice; the intended comparison (matching the `D_i` and `R_j` row
   action lemmas and the `C_m` column action lemma) is `$p < m$` comparing `$C_p$` and `$C_m$`,
   formalized in `rowRank_lcsTerm_colAlgK_low` and `rowRank_lcsTerm_colAlgK_high`.
2. In the commutator support formula and table of Section 4.4 of `arXiv:2406.17833`, the omitted
   pairs of $[D_i, D_i]$ end at $E_{i+k-1,i+k+1}$ and $E_{i+k-3,i+k}$ (rather than $E_{i+k,i+k+2}$
   and $E_{i+k-2,i+k+1}$), so in table Cases 1 and 4 the true codimensions of $[D_i, D_i]$ in
   $\mathcal E$ are $2k - 1$ and $2k - 2$ (not $2k$ and $2k - 1$), giving the uniform gap
   $\dim [R_i, R_i] - \dim [D_i, D_i] = k - 2$ across all six cases
   (`card_sdiff_supportMul_diagPairsK`, `finrank_commutatorSub_rowAlgK_eq_add`).
3. Theorem `classification of d_i, r_j, and C_m` of `arXiv:2406.17833` states that for $k > 2$,
   "$D_i, R_j, C_m$ are not pairwise conjugate", contradicting the explicit $(k+1)$-cycle conjugacy
   $C_i \sim R_i$ proved immediately above it; for $k \ge 3$, $R_i$ and $C_j$ are conjugate iff
   $i = j$, while $D_i$ is conjugate to neither $R_j$ nor $C_j$ (`codimK_classification_gt_two`).
See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Part 1: Definitions, transitivity, and dimensions of `D_i`, `R_j`, `C_m` -/

/-- Support of the codimension-$k$ diagonal nilpotent algebra $D_i$ (0-indexed `i : Fin (n - k)`),
removing the $k$ consecutive superdiagonal pairs `(i, i + 1), ..., (i + k - 1, i + k)`. -/
def diagPairsK (n k : ℕ) (i : Fin (n - k)) : Finset (Fin n × Fin n) :=
  (upperPairs n).filter fun p ↦
    ¬(p.2.val = p.1.val + 1 ∧ i.val ≤ p.1.val ∧ p.1.val < i.val + k)

lemma diagPairsK_def (n k : ℕ) (i : Fin (n - k)) :
    diagPairsK n k i = (upperPairs n).filter fun p ↦
      ¬(p.2.val = p.1.val + 1 ∧ i.val ≤ p.1.val ∧ p.1.val < i.val + k) := by rfl

@[simp]
lemma mem_diagPairsK_iff {n k : ℕ} {i : Fin (n - k)} {p : Fin n × Fin n} :
    p ∈ diagPairsK n k i ↔
      p.1 < p.2 ∧ ¬(p.2.val = p.1.val + 1 ∧ i.val ≤ p.1.val ∧ p.1.val < i.val + k) := by
  simp [diagPairsK]

lemma diagPairsK_subset_upperPairs (n k : ℕ) (i : Fin (n - k)) :
    diagPairsK n k i ⊆ upperPairs n :=
  Finset.filter_subset _ _

/-- `diagPairsK n k i` is transitively closed. -/
lemma isTransClosed_diagPairsK (n k : ℕ) (i : Fin (n - k)) :
    IsTransClosed (diagPairsK n k i) := by
  rw [isTransClosed_def]
  intro a b c hab hbc
  simp only [mem_diagPairsK_iff, Fin.lt_def] at hab hbc ⊢
  omega

/-- Support of the codimension-$k$ row nilpotent algebra $R_i$ (0-indexed `i : Fin (n - k)`),
removing the $k$ consecutive row-$i$ pairs `(i, i + 1), ..., (i, i + k)`. -/
def rowPairsK (n k : ℕ) (i : Fin (n - k)) : Finset (Fin n × Fin n) :=
  (upperPairs n).filter fun p ↦ ¬(p.1.val = i.val ∧ p.2.val ≤ i.val + k)

lemma rowPairsK_def (n k : ℕ) (i : Fin (n - k)) :
    rowPairsK n k i =
      (upperPairs n).filter fun p ↦ ¬(p.1.val = i.val ∧ p.2.val ≤ i.val + k) := by rfl

@[simp]
lemma mem_rowPairsK_iff {n k : ℕ} {i : Fin (n - k)} {p : Fin n × Fin n} :
    p ∈ rowPairsK n k i ↔ p.1 < p.2 ∧ ¬(p.1.val = i.val ∧ p.2.val ≤ i.val + k) := by
  simp [rowPairsK]

lemma rowPairsK_subset_upperPairs (n k : ℕ) (i : Fin (n - k)) :
    rowPairsK n k i ⊆ upperPairs n :=
  Finset.filter_subset _ _

/-- `rowPairsK n k i` is transitively closed. -/
lemma isTransClosed_rowPairsK (n k : ℕ) (i : Fin (n - k)) :
    IsTransClosed (rowPairsK n k i) := by
  rw [isTransClosed_def]
  intro a b c hab hbc
  simp only [mem_rowPairsK_iff, Fin.lt_def] at hab hbc ⊢
  omega

/-- Support of the codimension-$k$ column nilpotent algebra $C_i$ (0-indexed `i : Fin (n - k)`),
removing the $k$ consecutive column-$(i + k)$ pairs `(i, i + k), ..., (i + k - 1, i + k)`. -/
def colPairsK (n k : ℕ) (i : Fin (n - k)) : Finset (Fin n × Fin n) :=
  (upperPairs n).filter fun p ↦ ¬(p.2.val = i.val + k ∧ i.val ≤ p.1.val)

lemma colPairsK_def (n k : ℕ) (i : Fin (n - k)) :
    colPairsK n k i =
      (upperPairs n).filter fun p ↦ ¬(p.2.val = i.val + k ∧ i.val ≤ p.1.val) := by rfl

@[simp]
lemma mem_colPairsK_iff {n k : ℕ} {i : Fin (n - k)} {p : Fin n × Fin n} :
    p ∈ colPairsK n k i ↔ p.1 < p.2 ∧ ¬(p.2.val = i.val + k ∧ i.val ≤ p.1.val) := by
  simp [colPairsK]

lemma colPairsK_subset_upperPairs (n k : ℕ) (i : Fin (n - k)) :
    colPairsK n k i ⊆ upperPairs n :=
  Finset.filter_subset _ _

/-- `colPairsK n k i` is transitively closed. -/
lemma isTransClosed_colPairsK (n k : ℕ) (i : Fin (n - k)) :
    IsTransClosed (colPairsK n k i) := by
  rw [isTransClosed_def]
  intro a b c hab hbc
  simp only [mem_colPairsK_iff, Fin.lt_def] at hab hbc ⊢
  omega

/-- Cardinality of `diagPairsK n k i` satisfies `card + k = n(n - 1)/2`. -/
theorem card_diagPairsK_add (n k : ℕ) (i : Fin (n - k)) :
    (diagPairsK n k i).card + k = n * (n - 1) / 2 := by
  have hi : i.val + k < n := by omega
  have hcompl : (upperPairs n \ diagPairsK n k i).card = k := by
    trans (Finset.range k).card
    · refine Finset.card_bij (fun p _ ↦ p.1.val - i.val) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_diagPairsK_iff] at hp
        exact Finset.mem_range.mpr (by omega)
      · intro p hp q hq heq
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_diagPairsK_iff] at hp hq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(⟨i.val + t, by omega⟩, ⟨i.val + t + 1, by omega⟩), ?_, by dsimp; omega⟩
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_diagPairsK_iff, Fin.lt_def, true_and]
        omega
    · exact Finset.card_range k
  have hsum := Finset.card_sdiff_add_card_eq_card (diagPairsK_subset_upperPairs n k i)
  rw [hcompl, card_upperPairs] at hsum
  omega

/-- Cardinality of `diagPairsK n k i` is `n(n - 1)/2 - k`. -/
theorem card_diagPairsK (n k : ℕ) (i : Fin (n - k)) :
    (diagPairsK n k i).card = n * (n - 1) / 2 - k := by
  have h := card_diagPairsK_add n k i; omega

/-- Cardinality of `rowPairsK n k i` satisfies `card + k = n(n - 1)/2`. -/
theorem card_rowPairsK_add (n k : ℕ) (i : Fin (n - k)) :
    (rowPairsK n k i).card + k = n * (n - 1) / 2 := by
  have hi : i.val + k < n := by omega
  have hcompl : (upperPairs n \ rowPairsK n k i).card = k := by
    trans (Finset.range k).card
    · refine Finset.card_bij (fun p _ ↦ p.2.val - (i.val + 1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_rowPairsK_iff, Fin.lt_def] at hp
        exact Finset.mem_range.mpr (by omega)
      · intro p hp q hq heq
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_rowPairsK_iff, Fin.lt_def] at hp hq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(⟨i.val, by omega⟩, ⟨i.val + 1 + t, by omega⟩), ?_, by dsimp; omega⟩
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_rowPairsK_iff, Fin.lt_def, true_and]
        omega
    · exact Finset.card_range k
  have hsum := Finset.card_sdiff_add_card_eq_card (rowPairsK_subset_upperPairs n k i)
  rw [hcompl, card_upperPairs] at hsum
  omega

/-- Cardinality of `rowPairsK n k i` is `n(n - 1)/2 - k`. -/
theorem card_rowPairsK (n k : ℕ) (i : Fin (n - k)) :
    (rowPairsK n k i).card = n * (n - 1) / 2 - k := by
  have h := card_rowPairsK_add n k i; omega

/-- Cardinality of `colPairsK n k i` satisfies `card + k = n(n - 1)/2`. -/
theorem card_colPairsK_add (n k : ℕ) (i : Fin (n - k)) :
    (colPairsK n k i).card + k = n * (n - 1) / 2 := by
  have hi : i.val + k < n := by omega
  have hcompl : (upperPairs n \ colPairsK n k i).card = k := by
    trans (Finset.range k).card
    · refine Finset.card_bij (fun p _ ↦ p.1.val - i.val) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_colPairsK_iff, Fin.lt_def] at hp
        exact Finset.mem_range.mpr (by omega)
      · intro p hp q hq heq
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_colPairsK_iff, Fin.lt_def] at hp hq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(⟨i.val + t, by omega⟩, ⟨i.val + k, by omega⟩), ?_, by dsimp; omega⟩
        simp only [Finset.mem_sdiff, mem_upperPairs_iff, mem_colPairsK_iff, Fin.lt_def, true_and]
        omega
    · exact Finset.card_range k
  have hsum := Finset.card_sdiff_add_card_eq_card (colPairsK_subset_upperPairs n k i)
  rw [hcompl, card_upperPairs] at hsum
  omega

/-- Cardinality of `colPairsK n k i` is `n(n - 1)/2 - k`. -/
theorem card_colPairsK (n k : ℕ) (i : Fin (n - k)) :
    (colPairsK n k i).card = n * (n - 1) / 2 - k := by
  have h := card_colPairsK_add n k i; omega

/-- The codimension-$k$ diagonal nilpotent subalgebra $D_i \le \mathfrak{sl}(n, \mathbb C)$. -/
def diagAlgK (n k : ℕ) (i : Fin (n - k)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (diagPairsK n k i) (isTransClosed_diagPairsK n k i) ∅

lemma diagAlgK_def (n k : ℕ) (i : Fin (n - k)) :
    diagAlgK n k i = mkStdRegular (diagPairsK n k i) (isTransClosed_diagPairsK n k i) ∅ := by rfl

/-- The codimension-$k$ row nilpotent subalgebra $R_i \le \mathfrak{sl}(n, \mathbb C)$. -/
def rowAlgK (n k : ℕ) (i : Fin (n - k)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (rowPairsK n k i) (isTransClosed_rowPairsK n k i) ∅

lemma rowAlgK_def (n k : ℕ) (i : Fin (n - k)) :
    rowAlgK n k i = mkStdRegular (rowPairsK n k i) (isTransClosed_rowPairsK n k i) ∅ := by rfl

/-- The codimension-$k$ column nilpotent subalgebra $C_i \le \mathfrak{sl}(n, \mathbb C)$. -/
def colAlgK (n k : ℕ) (i : Fin (n - k)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (colPairsK n k i) (isTransClosed_colPairsK n k i) ∅

lemma colAlgK_def (n k : ℕ) (i : Fin (n - k)) :
    colAlgK n k i = mkStdRegular (colPairsK n k i) (isTransClosed_colPairsK n k i) ∅ := by rfl

/-- Dimension of `diagAlgK n k i` is `n(n - 1)/2 - k`. -/
theorem finrank_diagAlgK (n k : ℕ) (i : Fin (n - k)) :
    Module.finrank ℂ (diagAlgK n k i) = n * (n - 1) / 2 - k := by
  rw [diagAlgK_def, finrank_mkStdRegular _ (diagPairsK_subset_upperPairs n k i),
    card_diagPairsK, Finset.card_empty, add_zero]

/-- Dimension of `rowAlgK n k i` is `n(n - 1)/2 - k`. -/
theorem finrank_rowAlgK (n k : ℕ) (i : Fin (n - k)) :
    Module.finrank ℂ (rowAlgK n k i) = n * (n - 1) / 2 - k := by
  rw [rowAlgK_def, finrank_mkStdRegular _ (rowPairsK_subset_upperPairs n k i),
    card_rowPairsK, Finset.card_empty, add_zero]

/-- Dimension of `colAlgK n k i` is `n(n - 1)/2 - k`. -/
theorem finrank_colAlgK (n k : ℕ) (i : Fin (n - k)) :
    Module.finrank ℂ (colAlgK n k i) = n * (n - 1) / 2 - k := by
  rw [colAlgK_def, finrank_mkStdRegular _ (colPairsK_subset_upperPairs n k i),
    card_colPairsK, Finset.card_empty, add_zero]

/-- For `k = 1`, `diagPairsK n 1 i` coincides with `rowPairsK n 1 i`. -/
lemma diagPairsK_one_eq_rowPairsK (n : ℕ) (i : Fin (n - 1)) :
    diagPairsK n 1 i = rowPairsK n 1 i := by
  ext ⟨a, b⟩; simp only [mem_diagPairsK_iff, mem_rowPairsK_iff, Fin.lt_def]; omega

/-- For `k = 1`, `rowPairsK n 1 i` coincides with `colPairsK n 1 i`. -/
lemma rowPairsK_one_eq_colPairsK (n : ℕ) (i : Fin (n - 1)) :
    rowPairsK n 1 i = colPairsK n 1 i := by
  ext ⟨a, b⟩; simp only [mem_rowPairsK_iff, mem_colPairsK_iff, Fin.lt_def]; omega

/-- For `k = 1`, $D_i = R_i$. -/
theorem diagAlgK_one_eq_rowAlgK (n : ℕ) (i : Fin (n - 1)) :
    diagAlgK n 1 i = rowAlgK n 1 i := by
  rw [diagAlgK_def, rowAlgK_def,
    mkStdRegular_eq_iff (diagPairsK_subset_upperPairs n 1 i) (rowPairsK_subset_upperPairs n 1 i)]
  exact ⟨diagPairsK_one_eq_rowPairsK n i, rfl⟩

/-- For `k = 1`, $R_i = C_i$. -/
theorem rowAlgK_one_eq_colAlgK (n : ℕ) (i : Fin (n - 1)) :
    rowAlgK n 1 i = colAlgK n 1 i := by
  rw [rowAlgK_def, colAlgK_def,
    mkStdRegular_eq_iff (rowPairsK_subset_upperPairs n 1 i) (colPairsK_subset_upperPairs n 1 i)]
  exact ⟨rowPairsK_one_eq_colPairsK n i, rfl⟩

/-! ### Part 2: Explicit permutation conjugacies `C_i ~ R_i` and (`k = 2`) `D_i ~ R_i` -/

private lemma isSLConjugate_mkStdRegular_nilpotent_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    {S T : Finset (Fin n × Fin n)} (hS : S ⊆ upperPairs n) (hT : T ⊆ upperPairs n)
    {hcS : IsTransClosed S} {hcT : IsTransClosed T}
    (hST : ∀ p ∈ S, (σ p.1, σ p.2) ∈ T)
    (hTS : ∀ q ∈ T, (σ.symm q.1, σ.symm q.2) ∈ S) :
    IsSLConjugate (mkStdRegular S hcS ∅) (mkStdRegular T hcT ∅) := by
  refine isSLConjugate_of_signedPermSL σ ?_ ?_
  · intro X hX
    have hXsub : X ∈ (mkStdRegular S hcS ∅).toSubmodule := hX
    rw [mkStdRegular_toSubmodule_eq_span S hS hcS ∅] at hXsub
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact (mkStdRegular T hcT ∅).add_mem ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact (mkStdRegular T hcT ∅).smul_mem c ha) hXsub
    rintro _ (⟨⟨a, b⟩, hab, rfl⟩ | ⟨_, h, _⟩)
    · have hab_lt : a < b := mem_upperPairs_iff.mp (hS hab)
      obtain ⟨c, _, hc_eq⟩ := slConj_signedPermSL_eMat σ (ne_of_lt hab_lt)
      rw [hc_eq]
      have hmem : (σ a, σ b) ∈ T := hST (a, b) hab
      have hlt' : σ a < σ b := mem_upperPairs_iff.mp (hT hmem)
      exact (mkStdRegular T hcT ∅).smul_mem c ((eMat_mem_mkStdRegular_iff hlt').mpr hmem)
    · simp at h
  · intro Y hY
    have hYsub : Y ∈ (mkStdRegular T hcT ∅).toSubmodule := hY
    rw [mkStdRegular_toSubmodule_eq_span T hT hcT ∅] at hYsub
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact (mkStdRegular S hcS ∅).add_mem ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact (mkStdRegular S hcS ∅).smul_mem c ha) hYsub
    rintro _ (⟨⟨a, b⟩, hab, rfl⟩ | ⟨_, h, _⟩)
    · have hab_lt : a < b := mem_upperPairs_iff.mp (hT hab)
      have hpre : (σ.symm a, σ.symm b) ∈ S := hTS (a, b) hab
      have hpre_lt : σ.symm a < σ.symm b := mem_upperPairs_iff.mp (hS hpre)
      obtain ⟨c, hc0, hc_eq⟩ := slConj_signedPermSL_eMat σ (ne_of_lt hpre_lt)
      have hc_eq' : slConj (signedPermSL σ) (eMat (σ.symm a) (σ.symm b) (ne_of_lt hpre_lt)) =
          c • eMat a b (ne_of_lt hab_lt) := by
        simpa only [σ.apply_symm_apply] using hc_eq
      have hinv : slConj (signedPermSL σ)⁻¹ (eMat a b (ne_of_lt hab_lt)) =
          c⁻¹ • eMat (σ.symm a) (σ.symm b) (ne_of_lt hpre_lt) := by
        have h1 : slConj (signedPermSL σ)⁻¹
            (slConj (signedPermSL σ) (eMat (σ.symm a) (σ.symm b) (ne_of_lt hpre_lt))) =
            c • slConj (signedPermSL σ)⁻¹ (eMat a b (ne_of_lt hab_lt)) := by
          rw [hc_eq', map_smul]
        rw [← slConj_mul, inv_mul_cancel, slConj_one] at h1
        calc slConj (signedPermSL σ)⁻¹ (eMat a b (ne_of_lt hab_lt))
            = c⁻¹ • (c • slConj (signedPermSL σ)⁻¹ (eMat a b (ne_of_lt hab_lt))) := by
              rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = c⁻¹ • eMat (σ.symm a) (σ.symm b) (ne_of_lt hpre_lt) := by rw [← h1]
      rw [hinv]
      exact (mkStdRegular S hcS ∅).smul_mem c⁻¹ ((eMat_mem_mkStdRegular_iff hpre_lt).mpr hpre)
    · simp at h

/-- The $(k + 1)$-cycle on `{i, i + 1, ..., i + k} ⊆ Fin n` mapping `r ↦ r + 1` for
`i ≤ r < i + k`, `i + k ↦ i`, and fixing all indices outside `{i, ..., i + k}`. -/
def cyclePermK (n k : ℕ) (i : Fin (n - k)) : Equiv.Perm (Fin n) where
  toFun r :=
    if h1 : i.val ≤ r.val ∧ r.val < i.val + k then ⟨r.val + 1, by omega⟩
    else if r.val = i.val + k then ⟨i.val, by omega⟩
    else r
  invFun r :=
    if r.val = i.val then ⟨i.val + k, by omega⟩
    else if h2 : i.val < r.val ∧ r.val ≤ i.val + k then ⟨r.val - 1, by omega⟩
    else r
  left_inv r := by
    apply Fin.ext; dsimp only
    by_cases h1 : i.val ≤ r.val ∧ r.val < i.val + k
    · simp only [h1]
      have hne : r.val + 1 ≠ i.val := by omega
      have h2 : i.val < r.val + 1 ∧ r.val + 1 ≤ i.val + k := by omega
      simp [hne, h2]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : r.val = i.val + k
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        have h3 : r.val ≠ i.val := by omega
        have h4 : ¬(i.val < r.val ∧ r.val ≤ i.val + k) := by omega
        simp [h3, h4]
  right_inv r := by
    apply Fin.ext; dsimp only
    by_cases h1 : r.val = i.val
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val < r.val ∧ r.val ≤ i.val + k
      · simp only [h2]
        have h3 : i.val ≤ r.val - 1 ∧ r.val - 1 < i.val + k := by omega
        simp [h3]; omega
      · simp only [h2, ↓reduceDIte]
        have h3 : ¬(i.val ≤ r.val ∧ r.val < i.val + k) := by omega
        have h4 : r.val ≠ i.val + k := by omega
        simp [h3, h4]

@[simp]
lemma cyclePermK_val (n k : ℕ) (i : Fin (n - k)) (r : Fin n) :
    (cyclePermK n k i r).val =
      if i.val ≤ r.val ∧ r.val < i.val + k then r.val + 1
      else if r.val = i.val + k then i.val
      else r.val := by
  simp only [cyclePermK, Equiv.coe_fn_mk]
  split_ifs <;> rfl

@[simp]
lemma cyclePermK_symm_val (n k : ℕ) (i : Fin (n - k)) (r : Fin n) :
    ((cyclePermK n k i).symm r).val =
      if r.val = i.val then i.val + k
      else if i.val < r.val ∧ r.val ≤ i.val + k then r.val - 1
      else r.val := by
  simp only [cyclePermK, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

/-- For all `n`, `k`, and `i : Fin (n - k)`, the column algebra $C_i$ is
$\mathrm{SL}(n, \mathbb C)$-conjugate to the row algebra $R_i$ via the $(k + 1)$-cycle
`cyclePermK n k i`. -/
theorem isSLConjugate_colAlgK_rowAlgK (n k : ℕ) (i : Fin (n - k)) :
    IsSLConjugate (colAlgK n k i) (rowAlgK n k i) := by
  rw [colAlgK_def, rowAlgK_def]
  refine isSLConjugate_mkStdRegular_nilpotent_of_perm (cyclePermK n k i)
    (colPairsK_subset_upperPairs n k i) (rowPairsK_subset_upperPairs n k i) ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [mem_colPairsK_iff, Fin.lt_def] at hab
    simp only [mem_rowPairsK_iff, Fin.lt_def, cyclePermK_val]
    split_ifs <;> omega
  · rintro ⟨a, b⟩ hab
    simp only [mem_rowPairsK_iff, Fin.lt_def] at hab
    simp only [mem_colPairsK_iff, Fin.lt_def, cyclePermK_symm_val]
    split_ifs <;> omega

/-- For `k = 2`, the diagonal algebra $D_i$ is $\mathrm{SL}(n, \mathbb C)$-conjugate to the row
algebra $R_i$ via the transposition swapping `i` and `i + 1`. -/
theorem isSLConjugate_diagAlgK_rowAlgK_two (n : ℕ) (i : Fin (n - 2)) :
    IsSLConjugate (diagAlgK n 2 i) (rowAlgK n 2 i) := by
  have hi : i.val + 2 < n := by omega
  let x : Fin n := ⟨i.val, by omega⟩
  let y : Fin n := ⟨i.val + 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap x y
  have hσ_val : ∀ r : Fin n,
      (σ r).val = if r.val = i.val then i.val + 1
        else if r.val = i.val + 1 then i.val else r.val := by
    intro r
    by_cases h1 : r = x
    · subst h1; simp [σ, x, y]
    · by_cases h2 : r = y
      · subst h2
        simp [σ, x, y]
      · have h1' : r.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
        have h2' : r.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
        simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, h1', h2']
  rw [diagAlgK_def, rowAlgK_def]
  refine isSLConjugate_mkStdRegular_nilpotent_of_perm σ
    (diagPairsK_subset_upperPairs n 2 i) (rowPairsK_subset_upperPairs n 2 i) ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [mem_diagPairsK_iff, Fin.lt_def] at hab
    simp only [mem_rowPairsK_iff, Fin.lt_def, hσ_val]
    split_ifs <;> omega
  · rintro ⟨a, b⟩ hab
    simp only [mem_rowPairsK_iff, Fin.lt_def] at hab
    have hsymm : σ.symm = σ := Equiv.symm_swap x y
    simp only [hsymm, mem_diagPairsK_iff, Fin.lt_def, hσ_val]
    split_ifs <;> omega

/-- For `k = 2`, the diagonal algebra $D_i$ is $\mathrm{SL}(n, \mathbb C)$-conjugate to the column
algebra $C_i$. -/
theorem isSLConjugate_diagAlgK_colAlgK_two (n : ℕ) (i : Fin (n - 2)) :
    IsSLConjugate (diagAlgK n 2 i) (colAlgK n 2 i) :=
  (isSLConjugate_diagAlgK_rowAlgK_two n i).trans (isSLConjugate_colAlgK_rowAlgK n 2 i).symm

/-! ### Part 3: Column and row action lemmas for `D_i`, `R_j`, and `C_m` -/

private lemma image_fst_supportPow_diagPairsK_lt {n k : ℕ} (j : Fin (n - k)) :
    ∀ m : ℕ, j.val + k + m + 1 < n →
      (supportPow (diagPairsK n k j) m).image Prod.fst =
        Finset.univ.filter fun a : Fin n ↦ a.val + m + 1 < n
  | 0, hm => by
    ext a
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, b, hab, rfl⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at hab; omega
    · intro ha
      by_cases h2 : a.val + 2 < n
      · refine ⟨a, ⟨a.val + 2, h2⟩, ?_, rfl⟩
        simp only [mem_diagPairsK_iff, Fin.lt_def]; omega
      · refine ⟨a, ⟨a.val + 1, ha⟩, ?_, rfl⟩
        simp only [mem_diagPairsK_iff, Fin.lt_def]; omega
  | m + 1, hm => by
    have ih := image_fst_supportPow_diagPairsK_lt j m (by omega)
    ext a
    rw [mem_image_fst_supportPow_succ (diagPairsK_subset_upperPairs n k j)
      (isTransClosed_diagPairsK n k j) m a, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, har, hr⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at har; omega
    · intro ha
      by_cases h3 : a.val + m + 3 < n
      · refine ⟨⟨a.val + 2, by omega⟩, ?_, by dsimp; omega⟩
        simp only [mem_diagPairsK_iff, Fin.lt_def]; omega
      · refine ⟨⟨a.val + 1, by omega⟩, ?_, by dsimp; omega⟩
        simp only [mem_diagPairsK_iff, Fin.lt_def]; omega

private lemma image_fst_supportPow_diagPairsK_eq {n k : ℕ} (hk : 1 ≤ k) (j : Fin (n - k)) :
    (supportPow (diagPairsK n k j) (n - (j.val + k) - 1)).image Prod.fst =
      Finset.univ.filter fun a : Fin n ↦ a.val < j.val + k - 1 := by
  have hj : j.val + k < n := by omega
  cases hm : n - (j.val + k) - 1 with
  | zero =>
    ext a
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, b, hab, rfl⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at hab; omega
    · intro ha
      refine ⟨a, ⟨n - 1, by omega⟩, ?_, rfl⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def]; omega
  | succ m' =>
    have ih := image_fst_supportPow_diagPairsK_lt j m' (by omega)
    ext a
    rw [mem_image_fst_supportPow_succ (diagPairsK_subset_upperPairs n k j)
      (isTransClosed_diagPairsK n k j) m' a, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, har, hr⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at har; omega
    · intro ha
      refine ⟨⟨j.val + k, hj⟩, ?_, by dsimp; omega⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def]; omega

/-- Lemma `action of d_i on column vectors` (higher index): at lower-central-series exponent
`n - (j + k) - 1`, `diagAlgK n k j` acts on columns with image `coordSubspace n (j + k - 1)`. -/
theorem leftActionSpace_lcsTerm_diagAlgK_high {n k : ℕ} (hk : 1 ≤ k) (j : Fin (n - k)) :
    leftActionSpace (lcsTerm (diagAlgK n k j) (n - (j.val + k) - 1)) =
      coordSubspace n (j.val + k - 1) := by
  rw [diagAlgK_def, leftActionSpace_lcsTerm_mkStdRegular_nilpotent _
    (diagPairsK_subset_upperPairs n k j) (isTransClosed_diagPairsK n k j),
    image_fst_supportPow_diagPairsK_eq hk j, coordSubspace_eq_coordSupportSubspace]

/-- Lemma `action of d_i on column vectors` (lower index): for `i < j`, at exponent
`n - (j + k) - 1`, `diagAlgK n k i` acts on columns with image `coordSubspace n (j + k)`. -/
theorem leftActionSpace_lcsTerm_diagAlgK_low {n k : ℕ} {i j : Fin (n - k)} (hij : i < j) :
    leftActionSpace (lcsTerm (diagAlgK n k i) (n - (j.val + k) - 1)) =
      coordSubspace n (j.val + k) := by
  have hj : j.val + k < n := by omega
  have hlt : i.val + k + (n - (j.val + k) - 1) + 1 < n := by omega
  rw [diagAlgK_def, leftActionSpace_lcsTerm_mkStdRegular_nilpotent _
    (diagPairsK_subset_upperPairs n k i) (isTransClosed_diagPairsK n k i),
    image_fst_supportPow_diagPairsK_lt i _ hlt, coordSubspace_eq_coordSupportSubspace]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Column rank of `lcsTerm (diagAlgK n k j) (n - (j + k) - 1)` is `j + k - 1`. -/
theorem colRank_lcsTerm_diagAlgK_high {n k : ℕ} (hk : 1 ≤ k) (j : Fin (n - k)) :
    colRank (lcsTerm (diagAlgK n k j) (n - (j.val + k) - 1)) = j.val + k - 1 := by
  rw [colRank_def, leftActionSpace_lcsTerm_diagAlgK_high hk j, finrank_coordSubspace]; omega

/-- Column rank of `lcsTerm (diagAlgK n k i) (n - (j + k) - 1)` is `j + k` when `i < j`. -/
theorem colRank_lcsTerm_diagAlgK_low {n k : ℕ} {i j : Fin (n - k)} (hij : i < j) :
    colRank (lcsTerm (diagAlgK n k i) (n - (j.val + k) - 1)) = j.val + k := by
  rw [colRank_def, leftActionSpace_lcsTerm_diagAlgK_low hij, finrank_coordSubspace]; omega

private lemma image_snd_supportPow_diagPairsK_lt {n k : ℕ} (i : Fin (n - k)) :
    ∀ m : ℕ, m < i.val →
      (supportPow (diagPairsK n k i) m).image Prod.snd =
        Finset.univ.filter fun b : Fin n ↦ m + 1 ≤ b.val
  | 0, hm => by
    ext b
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨a, _, hab, rfl⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at hab; omega
    · intro hb
      refine ⟨⟨0, by omega⟩, b, ?_, rfl⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def]; omega
  | m + 1, hm => by
    have ih := image_snd_supportPow_diagPairsK_lt i m (by omega)
    ext b
    rw [mem_image_snd_supportPow_succ (diagPairsK_subset_upperPairs n k i)
      (isTransClosed_diagPairsK n k i) m b, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hrb⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at hrb; omega
    · intro hb
      refine ⟨⟨m + 1, by omega⟩, by dsimp; omega, ?_⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def]; omega

private lemma image_snd_supportPow_diagPairsK_eq {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k)) :
    (supportPow (diagPairsK n k i) i.val).image Prod.snd =
      Finset.univ.filter fun b : Fin n ↦ i.val + 2 ≤ b.val := by
  cases hi : i.val with
  | zero =>
    ext b
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨a, _, hab, rfl⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at hab; omega
    · intro hb
      refine ⟨⟨0, by omega⟩, b, ?_, rfl⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def]; omega
  | succ m' =>
    have ih := image_snd_supportPow_diagPairsK_lt i m' (by omega)
    ext b
    rw [mem_image_snd_supportPow_succ (diagPairsK_subset_upperPairs n k i)
      (isTransClosed_diagPairsK n k i) m' b, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hrb⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at hrb; omega
    · intro hb
      refine ⟨⟨m' + 1, by omega⟩, by dsimp; omega, ?_⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def]; omega

/-- Lemma `action of d_i on row vectors` (lower index): at exponent `i`, `diagAlgK n k i` acts on
row vectors with image `rowCoordSubspace n (i + 2)`. -/
theorem rightActionSpace_lcsTerm_diagAlgK_low {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k)) :
    rightActionSpace (lcsTerm (diagAlgK n k i) i.val) = rowCoordSubspace n (i.val + 2) := by
  rw [diagAlgK_def, rightActionSpace_lcsTerm_mkStdRegular_nilpotent _
    (diagPairsK_subset_upperPairs n k i) (isTransClosed_diagPairsK n k i),
    image_snd_supportPow_diagPairsK_eq hk i, rowCoordSubspace_eq_coordSupportSubspace]

/-- Lemma `action of d_i on row vectors` (higher index): for `i < j`, at exponent `i`,
`diagAlgK n k j` acts on row vectors with image `rowCoordSubspace n (i + 1)`. -/
theorem rightActionSpace_lcsTerm_diagAlgK_high {n k : ℕ} {i j : Fin (n - k)} (hij : i < j) :
    rightActionSpace (lcsTerm (diagAlgK n k j) i.val) = rowCoordSubspace n (i.val + 1) := by
  rw [diagAlgK_def, rightActionSpace_lcsTerm_mkStdRegular_nilpotent _
    (diagPairsK_subset_upperPairs n k j) (isTransClosed_diagPairsK n k j),
    image_snd_supportPow_diagPairsK_lt j i.val hij, rowCoordSubspace_eq_coordSupportSubspace]

/-- Row rank of `lcsTerm (diagAlgK n k i) i` is `n - (i + 2)`. -/
theorem rowRank_lcsTerm_diagAlgK_low {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k)) :
    rowRank (lcsTerm (diagAlgK n k i) i.val) = n - (i.val + 2) := by
  rw [rowRank_def, rightActionSpace_lcsTerm_diagAlgK_low hk i, finrank_rowCoordSubspace]

/-- Row rank of `lcsTerm (diagAlgK n k j) i` is `n - (i + 1)` when `i < j`. -/
theorem rowRank_lcsTerm_diagAlgK_high {n k : ℕ} {i j : Fin (n - k)} (hij : i < j) :
    rowRank (lcsTerm (diagAlgK n k j) i.val) = n - (i.val + 1) := by
  rw [rowRank_def, rightActionSpace_lcsTerm_diagAlgK_high hij, finrank_rowCoordSubspace]

private lemma image_fst_supportPow_rowPairsK_lt {n k : ℕ} (j : Fin (n - k)) :
    ∀ m : ℕ, j.val + k + m + 1 < n →
      (supportPow (rowPairsK n k j) m).image Prod.fst =
        Finset.univ.filter fun a : Fin n ↦ a.val + m + 1 < n
  | 0, hm => by
    ext a
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, b, hab, rfl⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at hab; omega
    · intro ha
      by_cases haj : a.val = j.val
      · refine ⟨a, ⟨j.val + k + 1, by omega⟩, ?_, rfl⟩
        simp only [mem_rowPairsK_iff, Fin.lt_def]; omega
      · refine ⟨a, ⟨a.val + 1, ha⟩, ?_, rfl⟩
        simp only [mem_rowPairsK_iff, Fin.lt_def]; omega
  | m + 1, hm => by
    have ih := image_fst_supportPow_rowPairsK_lt j m (by omega)
    ext a
    rw [mem_image_fst_supportPow_succ (rowPairsK_subset_upperPairs n k j)
      (isTransClosed_rowPairsK n k j) m a, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, har, hr⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at har; omega
    · intro ha
      by_cases haj : a.val = j.val
      · refine ⟨⟨j.val + k + 1, by omega⟩, ?_, by dsimp; omega⟩
        simp only [mem_rowPairsK_iff, Fin.lt_def]; omega
      · refine ⟨⟨a.val + 1, by omega⟩, ?_, by dsimp; omega⟩
        simp only [mem_rowPairsK_iff, Fin.lt_def]; omega

private lemma image_fst_supportPow_rowPairsK_eq {n k : ℕ} (j : Fin (n - k)) :
    (supportPow (rowPairsK n k j) (n - (j.val + k) - 1)).image Prod.fst =
      Finset.univ.filter fun a : Fin n ↦ a.val < j.val + k ∧ a.val ≠ j.val := by
  have hj : j.val + k < n := by omega
  cases hm : n - (j.val + k) - 1 with
  | zero =>
    ext a
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, b, hab, rfl⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at hab; omega
    · rintro ⟨ha, haj⟩
      refine ⟨a, ⟨a.val + 1, by omega⟩, ?_, rfl⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def]; omega
  | succ m' =>
    have ih := image_fst_supportPow_rowPairsK_lt j m' (by omega)
    ext a
    rw [mem_image_fst_supportPow_succ (rowPairsK_subset_upperPairs n k j)
      (isTransClosed_rowPairsK n k j) m' a, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, har, hr⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at har; omega
    · rintro ⟨ha, haj⟩
      refine ⟨⟨a.val + 1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def]; omega

/-- Lemma `action of r_j on column vectors` (lower index): for `i < j`, at exponent
`n - (j + k) - 1`, `rowAlgK n k i` acts on columns with image `coordSubspace n (j + k)`. -/
theorem leftActionSpace_lcsTerm_rowAlgK_low {n k : ℕ} {i j : Fin (n - k)} (hij : i < j) :
    leftActionSpace (lcsTerm (rowAlgK n k i) (n - (j.val + k) - 1)) =
      coordSubspace n (j.val + k) := by
  have hj : j.val + k < n := by omega
  have hlt : i.val + k + (n - (j.val + k) - 1) + 1 < n := by omega
  rw [rowAlgK_def, leftActionSpace_lcsTerm_mkStdRegular_nilpotent _
    (rowPairsK_subset_upperPairs n k i) (isTransClosed_rowPairsK n k i),
    image_fst_supportPow_rowPairsK_lt i _ hlt, coordSubspace_eq_coordSupportSubspace]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Lemma `action of r_j on column vectors` (higher index): column rank of
`lcsTerm (rowAlgK n k j) (n - (j + k) - 1)` is `j + k - 1`. -/
theorem colRank_lcsTerm_rowAlgK_high {n k : ℕ} (hk : 1 ≤ k) (j : Fin (n - k)) :
    colRank (lcsTerm (rowAlgK n k j) (n - (j.val + k) - 1)) = j.val + k - 1 := by
  have hj : j.val + k < n := by omega
  rw [rowAlgK_def, colRank_lcsTerm_mkStdRegular_nilpotent _
    (rowPairsK_subset_upperPairs n k j) (isTransClosed_rowPairsK n k j),
    image_fst_supportPow_rowPairsK_eq j]
  let S : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.val < j.val + k
  let x : Fin n := ⟨j.val, by omega⟩
  have heq : (Finset.univ.filter fun a : Fin n ↦ a.val < j.val + k ∧ a.val ≠ j.val) =
      S.erase x := by
    ext a
    simp only [S, x, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]
    omega
  have hx : x ∈ S := by simp only [S, x, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hScard : S.card = j.val + k := by
    have h1 := finrank_coordSubspace n (j.val + k)
    rw [coordSubspace_eq_coordSupportSubspace, finrank_coordSupportSubspace] at h1
    change S.card = _ at h1
    omega
  rw [heq, Finset.card_erase_of_mem hx, hScard]

/-- Column rank of `lcsTerm (rowAlgK n k i) (n - (j + k) - 1)` is `j + k` when `i < j`. -/
theorem colRank_lcsTerm_rowAlgK_low {n k : ℕ} {i j : Fin (n - k)} (hij : i < j) :
    colRank (lcsTerm (rowAlgK n k i) (n - (j.val + k) - 1)) = j.val + k := by
  rw [colRank_def, leftActionSpace_lcsTerm_rowAlgK_low hij, finrank_coordSubspace]; omega

private lemma image_snd_supportPow_rowPairsK_lt {n k : ℕ} (i : Fin (n - k)) :
    ∀ m : ℕ, m < i.val →
      (supportPow (rowPairsK n k i) m).image Prod.snd =
        Finset.univ.filter fun b : Fin n ↦ m + 1 ≤ b.val
  | 0, hm => by
    ext b
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨a, _, hab, rfl⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at hab; omega
    · intro hb
      refine ⟨⟨0, by omega⟩, b, ?_, rfl⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def]; omega
  | m + 1, hm => by
    have ih := image_snd_supportPow_rowPairsK_lt i m (by omega)
    ext b
    rw [mem_image_snd_supportPow_succ (rowPairsK_subset_upperPairs n k i)
      (isTransClosed_rowPairsK n k i) m b, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hrb⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at hrb; omega
    · intro hb
      refine ⟨⟨m + 1, by omega⟩, by dsimp; omega, ?_⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def]; omega

private lemma image_snd_supportPow_rowPairsK_eq {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k)) :
    (supportPow (rowPairsK n k i) i.val).image Prod.snd =
      Finset.univ.filter fun b : Fin n ↦ i.val + 2 ≤ b.val := by
  cases hi : i.val with
  | zero =>
    ext b
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨a, _, hab, rfl⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at hab; omega
    · intro hb
      refine ⟨⟨1, by omega⟩, b, ?_, rfl⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def]; omega
  | succ m' =>
    have ih := image_snd_supportPow_rowPairsK_lt i m' (by omega)
    ext b
    rw [mem_image_snd_supportPow_succ (rowPairsK_subset_upperPairs n k i)
      (isTransClosed_rowPairsK n k i) m' b, ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hrb⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at hrb; omega
    · intro hb
      refine ⟨⟨m' + 2, by omega⟩, by dsimp; omega, ?_⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def]; omega

/-- Lemma `action of r_j on row vectors` (lower index): at exponent `i`, `rowAlgK n k i` acts on
row vectors with image `rowCoordSubspace n (i + 2)`. -/
theorem rightActionSpace_lcsTerm_rowAlgK_low {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k)) :
    rightActionSpace (lcsTerm (rowAlgK n k i) i.val) = rowCoordSubspace n (i.val + 2) := by
  rw [rowAlgK_def, rightActionSpace_lcsTerm_mkStdRegular_nilpotent _
    (rowPairsK_subset_upperPairs n k i) (isTransClosed_rowPairsK n k i),
    image_snd_supportPow_rowPairsK_eq hk i, rowCoordSubspace_eq_coordSupportSubspace]

/-- Lemma `action of r_j on row vectors` (higher index): for `i < j`, at exponent `i`,
`rowAlgK n k j` acts on row vectors with image `rowCoordSubspace n (i + 1)`. -/
theorem rightActionSpace_lcsTerm_rowAlgK_high {n k : ℕ} {i j : Fin (n - k)} (hij : i < j) :
    rightActionSpace (lcsTerm (rowAlgK n k j) i.val) = rowCoordSubspace n (i.val + 1) := by
  rw [rowAlgK_def, rightActionSpace_lcsTerm_mkStdRegular_nilpotent _
    (rowPairsK_subset_upperPairs n k j) (isTransClosed_rowPairsK n k j),
    image_snd_supportPow_rowPairsK_lt j i.val hij, rowCoordSubspace_eq_coordSupportSubspace]

/-- Row rank of `lcsTerm (rowAlgK n k i) i` is `n - (i + 2)`. -/
theorem rowRank_lcsTerm_rowAlgK_low {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k)) :
    rowRank (lcsTerm (rowAlgK n k i) i.val) = n - (i.val + 2) := by
  rw [rowRank_def, rightActionSpace_lcsTerm_rowAlgK_low hk i, finrank_rowCoordSubspace]

/-- Row rank of `lcsTerm (rowAlgK n k j) i` is `n - (i + 1)` when `i < j`. -/
theorem rowRank_lcsTerm_rowAlgK_high {n k : ℕ} {i j : Fin (n - k)} (hij : i < j) :
    rowRank (lcsTerm (rowAlgK n k j) i.val) = n - (i.val + 1) := by
  rw [rowRank_def, rightActionSpace_lcsTerm_rowAlgK_high hij, finrank_rowCoordSubspace]

/-- Lemma `action of c_m on column vectors` (higher index): column rank of
`lcsTerm (colAlgK n k m) (n - (m + k) - 1)` is `m + k - 1`. -/
theorem colRank_lcsTerm_colAlgK_high {n k : ℕ} (hk : 1 ≤ k) (m : Fin (n - k)) :
    colRank (lcsTerm (colAlgK n k m) (n - (m.val + k) - 1)) = m.val + k - 1 := by
  rw [(isSLConjugate_colAlgK_rowAlgK n k m).lcsTerm_colRank_eq, colRank_lcsTerm_rowAlgK_high hk m]

/-- Lemma `action of c_m on column vectors` (lower index): for `p < m`, column rank of
`lcsTerm (colAlgK n k p) (n - (m + k) - 1)` is `m + k`. -/
theorem colRank_lcsTerm_colAlgK_low {n k : ℕ} {p m : Fin (n - k)} (hpm : p < m) :
    colRank (lcsTerm (colAlgK n k p) (n - (m.val + k) - 1)) = m.val + k := by
  rw [(isSLConjugate_colAlgK_rowAlgK n k p).lcsTerm_colRank_eq, colRank_lcsTerm_rowAlgK_low hpm]

/-- Lemma `action of c_m on row vectors` (lower index): row rank of
`lcsTerm (colAlgK n k p) p` is `n - (p + 2)`. -/
theorem rowRank_lcsTerm_colAlgK_low {n k : ℕ} (hk : 1 ≤ k) (p : Fin (n - k)) :
    rowRank (lcsTerm (colAlgK n k p) p.val) = n - (p.val + 2) := by
  rw [(isSLConjugate_colAlgK_rowAlgK n k p).lcsTerm_rowRank_eq, rowRank_lcsTerm_rowAlgK_low hk p]

/-- Lemma `action of c_m on row vectors` (higher index): for `p < m`, row rank of
`lcsTerm (colAlgK n k m) p` is `n - (p + 1)`. -/
theorem rowRank_lcsTerm_colAlgK_high {n k : ℕ} {p m : Fin (n - k)} (hpm : p < m) :
    rowRank (lcsTerm (colAlgK n k m) p.val) = n - (p.val + 1) := by
  rw [(isSLConjugate_colAlgK_rowAlgK n k m).lcsTerm_rowRank_eq, rowRank_lcsTerm_rowAlgK_high hpm]

/-! ### Part 4: Commutator supports, uniform dimension gap, and main classification -/

/-- The set $\mathcal E$ of strictly upper-triangular pairs `(a, b)` with `b - a ≥ 2`. -/
def superUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (upperPairs n).filter fun p ↦ p.1.val + 2 ≤ p.2.val

lemma superUpperPairs_def (n : ℕ) :
    superUpperPairs n = (upperPairs n).filter fun p ↦ p.1.val + 2 ≤ p.2.val := by rfl

@[simp]
lemma mem_superUpperPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ superUpperPairs n ↔ p.1.val + 2 ≤ p.2.val := by
  simp only [superUpperPairs, Finset.mem_filter, mem_upperPairs_iff, Fin.lt_def]; omega

lemma supportMul_subset_superUpperPairs {n : ℕ} {S T : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperPairs n) (hT : T ⊆ upperPairs n) :
    supportMul S T ⊆ superUpperPairs n := by
  intro ⟨a, b⟩ hab
  obtain ⟨_, c, hac, hcb⟩ := mem_supportMul_iff.mp hab
  have h1 : a.val < c.val := mem_upperPairs_iff.mp (hS hac)
  have h2 : c.val < b.val := mem_upperPairs_iff.mp (hT hcb)
  simp only [mem_superUpperPairs_iff]; omega

/-- Exact description of the pairs in $\mathcal E$ missing from the commutator support of $D_i$
for `k ≥ 2`. -/
theorem not_mem_supportMul_diagPairsK_iff {n k : ℕ} (hk : 2 ≤ k) (i : Fin (n - k))
    {p : Fin n × Fin n} (hp : p ∈ superUpperPairs n) :
    p ∉ supportMul (diagPairsK n k i) (diagPairsK n k i) ↔
      (p.2.val = p.1.val + 2 ∧ i.val ≤ p.1.val + 1 ∧ p.1.val < i.val + k) ∨
      (p.2.val = p.1.val + 3 ∧ i.val ≤ p.1.val ∧ p.1.val + 2 < i.val + k) := by
  rcases p with ⟨a, b⟩
  simp only [mem_superUpperPairs_iff] at hp
  have hab_u : (a, b) ∈ upperPairs n := mem_upperPairs_iff.mpr (by rw [Fin.lt_def]; dsimp; omega)
  simp only [mem_supportMul_iff, hab_u, true_and, not_exists, not_and]
  constructor
  · intro h
    by_cases h2 : b.val = a.val + 2
    · left; refine ⟨h2, ?_⟩
      have hc := h ⟨a.val + 1, by omega⟩
      simp only [mem_diagPairsK_iff, Fin.lt_def] at hc; omega
    · by_cases h3 : b.val = a.val + 3
      · right; refine ⟨h3, ?_⟩
        have hc1 := h ⟨a.val + 1, by omega⟩
        have hc2 := h ⟨a.val + 2, by omega⟩
        simp only [mem_diagPairsK_iff, Fin.lt_def] at hc1 hc2; omega
      · exfalso
        have hc := h ⟨a.val + 2, by omega⟩
        simp only [mem_diagPairsK_iff, Fin.lt_def] at hc; omega
  · rintro (⟨h2, hlo, hhi⟩ | ⟨h3, hlo, hhi⟩) c hac hcb <;>
      · simp only [mem_diagPairsK_iff, Fin.lt_def] at hac hcb; omega

/-- Exact description of the pairs in $\mathcal E$ missing from the commutator support of $R_i$
for `k ≥ 1`. -/
theorem not_mem_supportMul_rowPairsK_iff {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k))
    {p : Fin n × Fin n} (hp : p ∈ superUpperPairs n) :
    p ∉ supportMul (rowPairsK n k i) (rowPairsK n k i) ↔
      (p.1.val = i.val ∧ p.2.val ≤ i.val + k + 1) ∨
      (p.1.val + 1 = i.val ∧ p.2.val = p.1.val + 2) := by
  rcases p with ⟨a, b⟩
  simp only [mem_superUpperPairs_iff] at hp
  have hab_u : (a, b) ∈ upperPairs n := mem_upperPairs_iff.mpr (by rw [Fin.lt_def]; dsimp; omega)
  simp only [mem_supportMul_iff, hab_u, true_and, not_exists, not_and]
  constructor
  · intro h
    by_cases hai : a.val = i.val
    · left; refine ⟨hai, ?_⟩
      by_contra hgt
      have hc := h ⟨i.val + k + 1, by omega⟩
      simp only [mem_rowPairsK_iff, Fin.lt_def] at hc; omega
    · by_cases h1 : a.val + 1 = i.val
      · right; refine ⟨h1, ?_⟩
        by_contra hne
        have hc := h ⟨a.val + 2, by omega⟩
        simp only [mem_rowPairsK_iff, Fin.lt_def] at hc; omega
      · exfalso
        have hc := h ⟨a.val + 1, by omega⟩
        simp only [mem_rowPairsK_iff, Fin.lt_def] at hc; omega
  · rintro (⟨hai, hhi⟩ | ⟨h1, h2⟩) c hac hcb <;>
      · simp only [mem_rowPairsK_iff, Fin.lt_def] at hac hcb; omega

/-- Exact description of the pairs in $\mathcal E$ missing from the commutator support of $C_i$
for `k ≥ 1`. -/
theorem not_mem_supportMul_colPairsK_iff {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k))
    {p : Fin n × Fin n} (hp : p ∈ superUpperPairs n) :
    p ∉ supportMul (colPairsK n k i) (colPairsK n k i) ↔
      (p.2.val = i.val + k ∧ i.val ≤ p.1.val + 1) ∨
      (p.1.val + 1 = i.val + k ∧ p.2.val = p.1.val + 2) := by
  rcases p with ⟨a, b⟩
  simp only [mem_superUpperPairs_iff] at hp
  have hab_u : (a, b) ∈ upperPairs n := mem_upperPairs_iff.mpr (by rw [Fin.lt_def]; dsimp; omega)
  simp only [mem_supportMul_iff, hab_u, true_and, not_exists, not_and]
  constructor
  · intro h
    by_cases hbi : b.val = i.val + k
    · left; refine ⟨hbi, ?_⟩
      by_contra hlt
      have hc := h ⟨i.val - 1, by omega⟩
      simp only [mem_colPairsK_iff, Fin.lt_def] at hc; omega
    · by_cases h1 : a.val + 1 = i.val + k
      · right; refine ⟨h1, ?_⟩
        by_contra hne
        have hc := h ⟨b.val - 1, by omega⟩
        simp only [mem_colPairsK_iff, Fin.lt_def] at hc; omega
      · exfalso
        by_cases hmid : b.val - 1 = i.val + k
        · have hc := h ⟨a.val + 1, by omega⟩
          simp only [mem_colPairsK_iff, Fin.lt_def] at hc; omega
        · have hc := h ⟨b.val - 1, by omega⟩
          simp only [mem_colPairsK_iff, Fin.lt_def] at hc; omega
  · rintro (⟨hbi, hlo⟩ | ⟨h1, h2⟩) c hac hcb <;>
      · simp only [mem_colPairsK_iff, Fin.lt_def] at hac hcb; omega

/-- Exact codimension of `[D_i, D_i]` inside $\mathcal E$ for `k ≥ 2`, holding uniformly across all
boundary positions of `i : Fin (n - k)`. -/
theorem card_sdiff_supportMul_diagPairsK {n k : ℕ} (hk : 2 ≤ k) (i : Fin (n - k)) :
    (superUpperPairs n \ supportMul (diagPairsK n k i) (diagPairsK n k i)).card =
      2 * k - 1 - (if i.val = 0 then 1 else 0) - (if i.val + k + 1 = n then 1 else 0) := by
  have hi : i.val + k < n := by omega
  let A : Finset (Fin n × Fin n) := (superUpperPairs n).filter fun p ↦
    p.2.val = p.1.val + 2 ∧ i.val ≤ p.1.val + 1 ∧ p.1.val < i.val + k
  let B : Finset (Fin n × Fin n) := (superUpperPairs n).filter fun p ↦
    p.2.val = p.1.val + 3 ∧ i.val ≤ p.1.val ∧ p.1.val + 2 < i.val + k
  have hunion : superUpperPairs n \ supportMul (diagPairsK n k i) (diagPairsK n k i) = A ∪ B := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hnot⟩
      rcases (not_mem_supportMul_diagPairsK_iff hk i hp).mp hnot with hA | hB
      · exact Or.inl ⟨hp, hA⟩
      · exact Or.inr ⟨hp, hB⟩
    · rintro (⟨hp, hA⟩ | ⟨hp, hB⟩)
      · exact ⟨hp, (not_mem_supportMul_diagPairsK_iff hk i hp).mpr (Or.inl hA)⟩
      · exact ⟨hp, (not_mem_supportMul_diagPairsK_iff hk i hp).mpr (Or.inr hB)⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB; omega
  let lo : ℕ := if i.val = 0 then 0 else i.val - 1
  let hi' : ℕ := if i.val + k + 1 = n then i.val + k - 1 else i.val + k
  have hAcard : A.card = hi' - lo := by
    trans (Finset.range (hi' - lo)).card
    · refine Finset.card_bij (fun p _ ↦ p.1.val - lo) ?_ ?_ ?_
      · intro p hp
        simp only [A, Finset.mem_filter, mem_superUpperPairs_iff] at hp
        rw [Finset.mem_range]; dsimp only [lo, hi']; split_ifs <;> omega
      · intro p hp q hq heq
        simp only [A, Finset.mem_filter, mem_superUpperPairs_iff] at hp hq
        have hlo_p : lo ≤ p.1.val := by dsimp only [lo]; split_ifs <;> omega
        have hlo_q : lo ≤ q.1.val := by dsimp only [lo]; split_ifs <;> omega
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro t ht
        rw [Finset.mem_range] at ht
        have hbounds : lo + t + 2 < n ∧ i.val ≤ lo + t + 1 ∧ lo + t < i.val + k := by
          dsimp only [lo, hi'] at ht ⊢; split_ifs at ht ⊢ <;> omega
        refine ⟨(⟨lo + t, by omega⟩, ⟨lo + t + 2, hbounds.1⟩), ?_, by dsimp; omega⟩
        simp only [A, Finset.mem_filter, mem_superUpperPairs_iff, true_and]; omega
    · exact Finset.card_range _
  have hBcard : B.card = k - 2 := by
    trans (Finset.range (k - 2)).card
    · refine Finset.card_bij (fun p _ ↦ p.1.val - i.val) ?_ ?_ ?_
      · intro p hp
        simp only [B, Finset.mem_filter, mem_superUpperPairs_iff] at hp
        exact Finset.mem_range.mpr (by omega)
      · intro p hp q hq heq
        simp only [B, Finset.mem_filter, mem_superUpperPairs_iff] at hp hq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(⟨i.val + t, by omega⟩, ⟨i.val + t + 3, by omega⟩), ?_, by dsimp; omega⟩
        simp only [B, Finset.mem_filter, mem_superUpperPairs_iff, true_and]; omega
    · exact Finset.card_range _
  rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
  dsimp only [lo, hi']; split_ifs <;> omega

/-- Exact codimension of `[R_i, R_i]` inside $\mathcal E$ for `k ≥ 1`, holding uniformly across all
boundary positions of `i : Fin (n - k)`. -/
theorem card_sdiff_supportMul_rowPairsK {n k : ℕ} (hk : 1 ≤ k) (i : Fin (n - k)) :
    (superUpperPairs n \ supportMul (rowPairsK n k i) (rowPairsK n k i)).card =
      k + 1 - (if i.val = 0 then 1 else 0) - (if i.val + k + 1 = n then 1 else 0) := by
  have hi : i.val + k < n := by omega
  let A : Finset (Fin n × Fin n) := (superUpperPairs n).filter fun p ↦
    p.1.val = i.val ∧ p.2.val ≤ i.val + k + 1
  let B : Finset (Fin n × Fin n) := (superUpperPairs n).filter fun p ↦
    p.1.val + 1 = i.val ∧ p.2.val = p.1.val + 2
  have hunion : superUpperPairs n \ supportMul (rowPairsK n k i) (rowPairsK n k i) = A ∪ B := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hnot⟩
      rcases (not_mem_supportMul_rowPairsK_iff hk i hp).mp hnot with hA | hB
      · exact Or.inl ⟨hp, hA⟩
      · exact Or.inr ⟨hp, hB⟩
    · rintro (⟨hp, hA⟩ | ⟨hp, hB⟩)
      · exact ⟨hp, (not_mem_supportMul_rowPairsK_iff hk i hp).mpr (Or.inl hA)⟩
      · exact ⟨hp, (not_mem_supportMul_rowPairsK_iff hk i hp).mpr (Or.inr hB)⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB; omega
  let m : ℕ := k - (if i.val + k + 1 = n then 1 else 0)
  have hAcard : A.card = m := by
    trans (Finset.range m).card
    · refine Finset.card_bij (fun p _ ↦ p.2.val - (i.val + 2)) ?_ ?_ ?_
      · intro p hp
        simp only [A, Finset.mem_filter, mem_superUpperPairs_iff] at hp
        rw [Finset.mem_range]; dsimp only [m]; split_ifs <;> omega
      · intro p hp q hq heq
        simp only [A, Finset.mem_filter, mem_superUpperPairs_iff] at hp hq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro t ht
        rw [Finset.mem_range] at ht
        have hbound : i.val + 2 + t < n ∧ i.val + 2 + t ≤ i.val + k + 1 := by
          dsimp only [m] at ht; split_ifs at ht <;> omega
        refine ⟨(⟨i.val, by omega⟩, ⟨i.val + 2 + t, hbound.1⟩), ?_, by dsimp; omega⟩
        simp only [A, Finset.mem_filter, mem_superUpperPairs_iff, true_and]; omega
    · exact Finset.card_range _
  have hBcard : B.card = 1 - (if i.val = 0 then 1 else 0) := by
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, Nat.sub_self]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp; simp only [B, Finset.mem_filter] at hp; omega
    · simp only [hi0, ↓reduceIte, Nat.sub_zero]
      have hBeq : B = {(⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩)} := by
        ext ⟨a, b⟩
        simp only [B, Finset.mem_filter, mem_superUpperPairs_iff, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff]
        omega
      rw [hBeq, Finset.card_singleton]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
  dsimp only [m]; split_ifs <;> omega

/-- Uniform commutator dimension gap: for `k ≥ 2` and every `i : Fin (n - k)`,
`dim [R_i, R_i] = dim [D_i, D_i] + (k - 2)`. -/
theorem finrank_commutatorSub_rowAlgK_eq_add {n k : ℕ} (hk : 2 ≤ k) (i : Fin (n - k)) :
    Module.finrank ℂ (commutatorSub (rowAlgK n k i)) =
      Module.finrank ℂ (commutatorSub (diagAlgK n k i)) + (k - 2) := by
  have hDsub : supportMul (diagPairsK n k i) (diagPairsK n k i) ⊆ superUpperPairs n :=
    supportMul_subset_superUpperPairs (diagPairsK_subset_upperPairs n k i)
      (diagPairsK_subset_upperPairs n k i)
  have hRsub : supportMul (rowPairsK n k i) (rowPairsK n k i) ⊆ superUpperPairs n :=
    supportMul_subset_superUpperPairs (rowPairsK_subset_upperPairs n k i)
      (rowPairsK_subset_upperPairs n k i)
  have hDdim : Module.finrank ℂ (commutatorSub (diagAlgK n k i)) =
      (supportMul (diagPairsK n k i) (diagPairsK n k i)).card := by
    rw [diagAlgK_def, commutatorSub_mkStdRegular_nilpotent _ (diagPairsK_subset_upperPairs n k i)
      (isTransClosed_diagPairsK n k i), finrank_mkStdRegular _ (supportMul_subset_upperPairs _ _),
      Finset.card_empty, add_zero]
  have hRdim : Module.finrank ℂ (commutatorSub (rowAlgK n k i)) =
      (supportMul (rowPairsK n k i) (rowPairsK n k i)).card := by
    rw [rowAlgK_def, commutatorSub_mkStdRegular_nilpotent _ (rowPairsK_subset_upperPairs n k i)
      (isTransClosed_rowPairsK n k i), finrank_mkStdRegular _ (supportMul_subset_upperPairs _ _),
      Finset.card_empty, add_zero]
  have hDsum := Finset.card_sdiff_add_card_eq_card hDsub
  have hRsum := Finset.card_sdiff_add_card_eq_card hRsub
  rw [card_sdiff_supportMul_diagPairsK hk i] at hDsum
  rw [card_sdiff_supportMul_rowPairsK (by omega) i] at hRsum
  rw [hDdim, hRdim]
  split_ifs at hDsum hRsum <;> omega

/-- For all `k` and `i`, `[C_i, C_i]` and `[R_i, R_i]` have the same dimension. -/
theorem finrank_commutatorSub_colAlgK_eq_rowAlgK (n k : ℕ) (i : Fin (n - k)) :
    Module.finrank ℂ (commutatorSub (colAlgK n k i)) =
      Module.finrank ℂ (commutatorSub (rowAlgK n k i)) :=
  (isSLConjugate_colAlgK_rowAlgK n k i).finrank_commutatorSub_eq

/-- Uniform commutator dimension gap between $C_i$ and $D_i$ for `k ≥ 2`:
`dim [C_i, C_i] = dim [D_i, D_i] + (k - 2)`. -/
theorem finrank_commutatorSub_colAlgK_eq_add {n k : ℕ} (hk : 2 ≤ k) (i : Fin (n - k)) :
    Module.finrank ℂ (commutatorSub (colAlgK n k i)) =
      Module.finrank ℂ (commutatorSub (diagAlgK n k i)) + (k - 2) := by
  rw [finrank_commutatorSub_colAlgK_eq_rowAlgK, finrank_commutatorSub_rowAlgK_eq_add hk i]

/-- For `k ≥ 1`, `diagAlgK n k i` is conjugate to `diagAlgK n k j` iff `i = j`. -/
theorem isSLConjugate_diagAlgK_iff {n k : ℕ} (hk : 1 ≤ k) (i j : Fin (n - k)) :
    IsSLConjugate (diagAlgK n k i) (diagAlgK n k j) ↔ i = j := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hcr := h.lcsTerm_colRank_eq (n - (j.val + k) - 1)
      rw [colRank_lcsTerm_diagAlgK_low hij, colRank_lcsTerm_diagAlgK_high hk j] at hcr; omega
    · rfl
    · have hcr := h.symm.lcsTerm_colRank_eq (n - (i.val + k) - 1)
      rw [colRank_lcsTerm_diagAlgK_low hji, colRank_lcsTerm_diagAlgK_high hk i] at hcr; omega
  · rintro rfl; exact IsSLConjugate.refl _

/-- For `k ≥ 1`, `rowAlgK n k i` is conjugate to `rowAlgK n k j` iff `i = j`. -/
theorem isSLConjugate_rowAlgK_iff {n k : ℕ} (hk : 1 ≤ k) (i j : Fin (n - k)) :
    IsSLConjugate (rowAlgK n k i) (rowAlgK n k j) ↔ i = j := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hcr := h.lcsTerm_colRank_eq (n - (j.val + k) - 1)
      rw [colRank_lcsTerm_rowAlgK_low hij, colRank_lcsTerm_rowAlgK_high hk j] at hcr; omega
    · rfl
    · have hcr := h.symm.lcsTerm_colRank_eq (n - (i.val + k) - 1)
      rw [colRank_lcsTerm_rowAlgK_low hji, colRank_lcsTerm_rowAlgK_high hk i] at hcr; omega
  · rintro rfl; exact IsSLConjugate.refl _

/-- For `k ≥ 1`, `colAlgK n k i` is conjugate to `colAlgK n k j` iff `i = j`. -/
theorem isSLConjugate_colAlgK_iff {n k : ℕ} (hk : 1 ≤ k) (i j : Fin (n - k)) :
    IsSLConjugate (colAlgK n k i) (colAlgK n k j) ↔ i = j := by
  constructor
  · intro h
    have hR : IsSLConjugate (rowAlgK n k i) (rowAlgK n k j) :=
      ((isSLConjugate_colAlgK_rowAlgK n k i).symm.trans h).trans
        (isSLConjugate_colAlgK_rowAlgK n k j)
    exact (isSLConjugate_rowAlgK_iff hk i j).mp hR
  · rintro rfl; exact IsSLConjugate.refl _

/-- For `k ≥ 1`, `rowAlgK n k i` is conjugate to `colAlgK n k j` iff `i = j`. -/
theorem isSLConjugate_rowAlgK_colAlgK_iff {n k : ℕ} (hk : 1 ≤ k) (i j : Fin (n - k)) :
    IsSLConjugate (rowAlgK n k i) (colAlgK n k j) ↔ i = j := by
  constructor
  · intro h
    exact (isSLConjugate_rowAlgK_iff hk i j).mp (h.trans (isSLConjugate_colAlgK_rowAlgK n k j))
  · rintro rfl; exact (isSLConjugate_colAlgK_rowAlgK n k i).symm

/-- For `k ≥ 1`, if `diagAlgK n k i` is conjugate to `rowAlgK n k j`, then `i = j`. -/
theorem eq_of_isSLConjugate_diagAlgK_rowAlgK {n k : ℕ} (hk : 1 ≤ k) {i j : Fin (n - k)}
    (h : IsSLConjugate (diagAlgK n k i) (rowAlgK n k j)) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hcr := h.lcsTerm_colRank_eq (n - (j.val + k) - 1)
    rw [colRank_lcsTerm_diagAlgK_low hij, colRank_lcsTerm_rowAlgK_high hk j] at hcr; omega
  · rfl
  · have hcr := h.symm.lcsTerm_colRank_eq (n - (i.val + k) - 1)
    rw [colRank_lcsTerm_rowAlgK_low hji, colRank_lcsTerm_diagAlgK_high hk i] at hcr; omega

/-- For `k ≥ 1`, if `diagAlgK n k i` is conjugate to `colAlgK n k j`, then `i = j`. -/
theorem eq_of_isSLConjugate_diagAlgK_colAlgK {n k : ℕ} (hk : 1 ≤ k) {i j : Fin (n - k)}
    (h : IsSLConjugate (diagAlgK n k i) (colAlgK n k j)) : i = j :=
  eq_of_isSLConjugate_diagAlgK_rowAlgK hk (h.trans (isSLConjugate_colAlgK_rowAlgK n k j))

/-- For `k ≥ 3`, `diagAlgK n k i` and `rowAlgK n k j` are never
$\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem not_isSLConjugate_diagAlgK_rowAlgK {n k : ℕ} (hk : 3 ≤ k) (i j : Fin (n - k)) :
    ¬ IsSLConjugate (diagAlgK n k i) (rowAlgK n k j) := by
  intro h
  have hij : i = j := eq_of_isSLConjugate_diagAlgK_rowAlgK (by omega) h
  subst hij
  have hdim := h.finrank_commutatorSub_eq
  rw [finrank_commutatorSub_rowAlgK_eq_add (by omega) i] at hdim
  omega

/-- For `k ≥ 3`, `diagAlgK n k i` and `colAlgK n k j` are never
$\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem not_isSLConjugate_diagAlgK_colAlgK {n k : ℕ} (hk : 3 ≤ k) (i j : Fin (n - k)) :
    ¬ IsSLConjugate (diagAlgK n k i) (colAlgK n k j) := fun h ↦
  not_isSLConjugate_diagAlgK_rowAlgK hk i j (h.trans (isSLConjugate_colAlgK_rowAlgK n k j))

/-- Theorem `classification of d_i, r_j, and C_m` for `k = 1`: $D_i = R_i = C_i$, and distinct
indices lie in distinct conjugacy classes. -/
theorem codimK_classification_eq_one (n : ℕ) (i j : Fin (n - 1)) :
    diagAlgK n 1 i = rowAlgK n 1 i ∧
    rowAlgK n 1 i = colAlgK n 1 i ∧
    (IsSLConjugate (diagAlgK n 1 i) (diagAlgK n 1 j) ↔ i = j) :=
  ⟨diagAlgK_one_eq_rowAlgK n i, rowAlgK_one_eq_colAlgK n i,
    isSLConjugate_diagAlgK_iff le_rfl i j⟩

/-- Theorem `classification of d_i, r_j, and C_m` for `k = 2`: all three families coalesce at each
index `i` ($D_i \sim R_i \sim C_i$) and separate across distinct indices. -/
theorem codimK_classification_eq_two (n : ℕ) (i j : Fin (n - 2)) :
    (IsSLConjugate (diagAlgK n 2 i) (rowAlgK n 2 j) ↔ i = j) ∧
    (IsSLConjugate (diagAlgK n 2 i) (colAlgK n 2 j) ↔ i = j) ∧
    (IsSLConjugate (rowAlgK n 2 i) (colAlgK n 2 j) ↔ i = j) := by
  refine ⟨⟨eq_of_isSLConjugate_diagAlgK_rowAlgK (by omega), ?_⟩,
    ⟨eq_of_isSLConjugate_diagAlgK_colAlgK (by omega), ?_⟩,
    isSLConjugate_rowAlgK_colAlgK_iff (by omega) i j⟩
  · rintro rfl; exact isSLConjugate_diagAlgK_rowAlgK_two n i
  · rintro rfl; exact isSLConjugate_diagAlgK_colAlgK_two n i

/-- Sharp Theorem `classification of d_i, r_j, and C_m` for `k ≥ 3`: each family separates its own
indices, `R_i` and `C_j` are conjugate iff `i = j` (correcting the pairwise-distinct remark in
Theorem `classification of d_i, r_j, and C_m` of `arXiv:2406.17833`), and `D_i` is conjugate to
neither `R_j` nor `C_j`. -/
theorem codimK_classification_gt_two {n k : ℕ} (hk : 3 ≤ k) (i j : Fin (n - k)) :
    (IsSLConjugate (diagAlgK n k i) (diagAlgK n k j) ↔ i = j) ∧
    (IsSLConjugate (rowAlgK n k i) (rowAlgK n k j) ↔ i = j) ∧
    (IsSLConjugate (colAlgK n k i) (colAlgK n k j) ↔ i = j) ∧
    (IsSLConjugate (rowAlgK n k i) (colAlgK n k j) ↔ i = j) ∧
    ¬ IsSLConjugate (diagAlgK n k i) (rowAlgK n k j) ∧
    ¬ IsSLConjugate (diagAlgK n k i) (colAlgK n k j) :=
  ⟨isSLConjugate_diagAlgK_iff (by omega) i j,
   isSLConjugate_rowAlgK_iff (by omega) i j,
   isSLConjugate_colAlgK_iff (by omega) i j,
   isSLConjugate_rowAlgK_colAlgK_iff (by omega) i j,
   not_isSLConjugate_diagAlgK_rowAlgK hk i j,
   not_isSLConjugate_diagAlgK_colAlgK hk i j⟩

end

end Papers.arxiv_2406_17833
