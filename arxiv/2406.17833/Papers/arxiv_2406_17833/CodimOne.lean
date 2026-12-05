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

public import Papers.arxiv_2406_17833.Normalizers

/-!
# Classification of Codimension-1 Upper-Triangular Regular Subalgebras

This module formalizes Section 4.1 of `arXiv:2406.17833`, classifying all codimension-1 standard
regular upper-triangular subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to
$\mathrm{SL}(n, \mathbb C)$-conjugacy.

There are $2(n - 1)$ such subalgebras (equivalently $2n - 2$ for $n \ge 1$), each of dimension
$\dim(\mathfrak{b}_n) - 1 = \frac{n(n + 1)}{2} - 2$ (for $n \ge 2$), partitioned into two disjoint
families of size $n - 1$:

* `algWithoutE i` ($L_{i,i+1} = \mathrm{span}((E \setminus \{E_{i,i+1}\}) \cup H)$), with
  nilpotent dimension $\frac{n(n - 1)}{2} - 1$;
* `algWithoutH i` ($L_i = \mathrm{span}(E \cup (H \setminus \{H_i\}))$), with nilpotent dimension
  $\frac{n(n - 1)}{2}$.

Every codimension-1 standard regular subalgebra lies in its own singleton
$\mathrm{SL}(n, \mathbb C)$-conjugacy class, giving exactly $2(n - 1)$ distinct conjugacy classes.

## Main declarations

* `algWithoutE`, `algWithoutH`: the two families of codimension-1 standard regular subalgebras,
  with exact dimensions and nilpotent dimensions.
* `isStdRegular_codim_one_iff`, `finsetCodimOneE`, `finsetCodimOneH`, `finsetCodimOne`: complete
  enumeration and exact cardinality $2(n - 1)$ (Theorem `full classification`).
* `not_isSLConjugate_algWithoutE_algWithoutH`: separation of the two families by nilpotent
  dimension (Theorem `full classification`).
* `isSLConjugate_algWithoutE_iff`: distinct conjugacy classes within `{L_{i,i+1}}`
  (Corollary `L_i lemma`).
* `isSLConjugate_algWithoutH_iff`: distinct conjugacy classes within `{L_i}`
  (Lemma `conjugacy for h_i`).
* `slConjSetoid`, `codimOne_conjugacy_classification`, `card_codimOne_conjugacyClasses`,
  `codimOne_complete_classification`: all codimension-1 standard regular subalgebras lie in
  singleton conjugacy classes, yielding $2(n - 1)$ classes
  (Theorem `complete class of one less than full`).

## Source correspondence

Corresponds to Section 4.1 (Theorem `full classification`, Corollary `L_i lemma`, Lemma
`conjugacy for h_i`, and Theorem `complete class of one less than full`) of `arXiv:2406.17833`.
Lemma `Nilpotent inductive classification` and Theorem `N_i theorem` are formalized in
`Papers.arxiv_2406_17833.Normalizers`.

## Formalization notes

In `arXiv:2406.17833`, Section 4.1 writes the codimension-1 dimension as $\frac{n(n+1)}{2} - 1$
rather than $\dim(\mathfrak{b}_n) - 1 = \frac{n(n+1)}{2} - 2$ (inheriting the $\dim \mathfrak{b}_n$
off-by-1 discrepancy noted in `Defs.lean`). All formal statements here use the exact codimension-1
condition `Module.finrank ℂ L + 1 = Module.finrank ℂ (upperSL n)` (equivalently
`Module.finrank ℂ L = n * (n + 1) / 2 - 2` for $n \ge 2$). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Codimension-1 families `L_{i, i+1}` and `L_i` -/

/-- The codimension-1 standard regular subalgebra $L_{i, i+1}$ spanned by
`(E \ {E_{i, i+1}}) ∪ H` (0-indexed `i : Fin (n - 1)`). -/
def algWithoutE {n : ℕ} (i : Fin (n - 1)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsWithoutE i) (isTransClosed_pairsWithoutE i) Finset.univ

lemma algWithoutE_def {n : ℕ} (i : Fin (n - 1)) :
    algWithoutE i =
      mkStdRegular (pairsWithoutE i) (isTransClosed_pairsWithoutE i) Finset.univ := by rfl

lemma algWithoutE_le_upperSL {n : ℕ} (i : Fin (n - 1)) :
    algWithoutE i ≤ upperSL n := by
  intro X hX
  rw [algWithoutE_def, mem_mkStdRegular_iff] at hX
  exact hX.1

lemma isStdRegular_algWithoutE {n : ℕ} (i : Fin (n - 1)) :
    IsStdRegular (algWithoutE i) := by
  rw [isStdRegular_def]
  exact ⟨pairsWithoutE i, pairsWithoutE_subset_upperPairs i,
    isTransClosed_pairsWithoutE i, Finset.univ, algWithoutE_def i⟩

@[simp]
lemma nilpotentPart_algWithoutE {n : ℕ} (i : Fin (n - 1)) :
    nilpotentPart (algWithoutE i) = nilpWithoutE i := by
  rw [algWithoutE_def, nilpotentPart_mkStdRegular, nilpWithoutE_def]

lemma finrank_algWithoutE_add_one {n : ℕ} (i : Fin (n - 1)) :
    Module.finrank ℂ (algWithoutE i) + 1 = Module.finrank ℂ (upperSL n) := by
  rw [algWithoutE_def, finrank_mkStdRegular _ (pairsWithoutE_subset_upperPairs i),
    Finset.card_univ, Fintype.card_fin, finrank_upperSL]
  have h := card_pairsWithoutE_add_one i
  omega

/-- Exact dimension of `algWithoutE i`: `dim (upperSL n) - 1`. -/
theorem finrank_algWithoutE {n : ℕ} (i : Fin (n - 1)) :
    Module.finrank ℂ (algWithoutE i) = Module.finrank ℂ (upperSL n) - 1 := by
  have h := finrank_algWithoutE_add_one i
  omega

/-- Explicit formula for `dim (algWithoutE i)`: `n * (n + 1) / 2 - 2`. -/
theorem finrank_algWithoutE_eq {n : ℕ} (i : Fin (n - 1)) :
    Module.finrank ℂ (algWithoutE i) = n * (n + 1) / 2 - 2 := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  rw [finrank_algWithoutE, finrank_upperSL_eq hn]
  omega

/-- Nilpotent dimension of `algWithoutE i` is `n * (n - 1) / 2 - 1`. -/
theorem nilpotentDim_algWithoutE {n : ℕ} (i : Fin (n - 1)) :
    nilpotentDim (algWithoutE i) = n * (n - 1) / 2 - 1 := by
  rw [algWithoutE_def, nilpotentDim_mkStdRegular _ (pairsWithoutE_subset_upperPairs i),
    card_pairsWithoutE]

/-- Distinct indices `i ≠ j` yield distinct subalgebras `algWithoutE i ≠ algWithoutE j`. -/
theorem algWithoutE_injective {n : ℕ} : Function.Injective (@algWithoutE n) := by
  intro i j heq
  rw [algWithoutE_def, algWithoutE_def,
    mkStdRegular_eq_iff (pairsWithoutE_subset_upperPairs i)
      (pairsWithoutE_subset_upperPairs j)] at heq
  by_contra hne
  have hmem : (idxCast i, idxSucc i) ∈ pairsWithoutE j := by
    rw [mem_pairsWithoutE_iff]
    refine ⟨?_, idxCast_lt_idxSucc i⟩
    intro hp
    exact hne (idxCast_injective (congrArg Prod.fst hp))
  rw [← heq.1, mem_pairsWithoutE_iff] at hmem
  exact hmem.1 rfl

@[simp]
lemma algWithoutE_inj {n : ℕ} {i j : Fin (n - 1)} :
    algWithoutE i = algWithoutE j ↔ i = j :=
  algWithoutE_injective.eq_iff

/-- The codimension-1 standard regular subalgebra $L_i$ spanned by `E ∪ (H \ {H_i})`
(0-indexed `i : Fin (n - 1)`). -/
def algWithoutH {n : ℕ} (i : Fin (n - 1)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (upperPairs n) (isTransClosed_upperPairs n) (Finset.univ.erase i)

lemma algWithoutH_def {n : ℕ} (i : Fin (n - 1)) :
    algWithoutH i =
      mkStdRegular (upperPairs n) (isTransClosed_upperPairs n) (Finset.univ.erase i) := by rfl

lemma algWithoutH_le_upperSL {n : ℕ} (i : Fin (n - 1)) :
    algWithoutH i ≤ upperSL n := by
  intro X hX
  rw [algWithoutH_def, mem_mkStdRegular_iff] at hX
  exact hX.1

lemma isStdRegular_algWithoutH {n : ℕ} (i : Fin (n - 1)) :
    IsStdRegular (algWithoutH i) := by
  rw [isStdRegular_def]
  exact ⟨upperPairs n, Finset.Subset.refl _, isTransClosed_upperPairs n,
    Finset.univ.erase i, algWithoutH_def i⟩

@[simp]
lemma nilpotentPart_algWithoutH {n : ℕ} (i : Fin (n - 1)) :
    nilpotentPart (algWithoutH i) = strictlyUpperSL n := by
  rw [algWithoutH_def, nilpotentPart_mkStdRegular, strictlyUpperSL_eq_mkStdRegular]

lemma finrank_algWithoutH_add_one {n : ℕ} (i : Fin (n - 1)) :
    Module.finrank ℂ (algWithoutH i) + 1 = Module.finrank ℂ (upperSL n) := by
  rw [algWithoutH_def, finrank_mkStdRegular _ (Finset.Subset.refl _),
    card_upperPairs, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, finrank_upperSL]
  have hi : i.val < n - 1 := i.isLt
  omega

/-- Exact dimension of `algWithoutH i`: `dim (upperSL n) - 1`. -/
theorem finrank_algWithoutH {n : ℕ} (i : Fin (n - 1)) :
    Module.finrank ℂ (algWithoutH i) = Module.finrank ℂ (upperSL n) - 1 := by
  have h := finrank_algWithoutH_add_one i
  omega

/-- Explicit formula for `dim (algWithoutH i)`: `n * (n + 1) / 2 - 2`. -/
theorem finrank_algWithoutH_eq {n : ℕ} (i : Fin (n - 1)) :
    Module.finrank ℂ (algWithoutH i) = n * (n + 1) / 2 - 2 := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  rw [finrank_algWithoutH, finrank_upperSL_eq hn]
  omega

/-- Nilpotent dimension of `algWithoutH i` is `n * (n - 1) / 2`. -/
theorem nilpotentDim_algWithoutH {n : ℕ} (i : Fin (n - 1)) :
    nilpotentDim (algWithoutH i) = n * (n - 1) / 2 := by
  rw [algWithoutH_def, nilpotentDim_mkStdRegular _ (Finset.Subset.refl _), card_upperPairs]

/-- Distinct indices `i ≠ j` yield distinct subalgebras `algWithoutH i ≠ algWithoutH j`. -/
theorem algWithoutH_injective {n : ℕ} : Function.Injective (@algWithoutH n) := by
  intro i j heq
  rw [algWithoutH_def, algWithoutH_def,
    mkStdRegular_eq_iff (Finset.Subset.refl _) (Finset.Subset.refl _)] at heq
  by_contra hne
  have hmem : j ∈ (Finset.univ : Finset (Fin (n - 1))).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
  rw [heq.2] at hmem
  exact (Finset.notMem_erase j Finset.univ) hmem

@[simp]
lemma algWithoutH_inj {n : ℕ} {i j : Fin (n - 1)} :
    algWithoutH i = algWithoutH j ↔ i = j :=
  algWithoutH_injective.eq_iff

/-- The two codimension-1 families are disjoint: `algWithoutE i ≠ algWithoutH j`. -/
theorem algWithoutE_ne_algWithoutH {n : ℕ} (i j : Fin (n - 1)) :
    algWithoutE i ≠ algWithoutH j := by
  intro heq
  have hdim := congrArg nilpotentDim heq
  rw [nilpotentDim_algWithoutE, nilpotentDim_algWithoutH] at hdim
  have hpos := card_pairsWithoutE_add_one i
  omega

/-! ### Theorem `full classification`: Complete enumeration and family separation -/

/-- Theorem `full classification` (enumeration): a Lie subalgebra `L` of
$\mathfrak{sl}(n, \mathbb C)$ is a codimension-1 standard regular subalgebra if and only if it is
either `algWithoutE i` or `algWithoutH i` for some `i : Fin (n - 1)`. -/
theorem isStdRegular_codim_one_iff {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    (IsStdRegular L ∧ Module.finrank ℂ L + 1 = Module.finrank ℂ (upperSL n)) ↔
      (∃ i : Fin (n - 1), L = algWithoutE i) ∨ (∃ i : Fin (n - 1), L = algWithoutH i) := by
  constructor
  · rintro ⟨hreg, hdim⟩
    rw [isStdRegular_def] at hreg
    obtain ⟨SE, hSE, hc, SH, rfl⟩ := hreg
    rw [finrank_mkStdRegular SE hSE hc SH, finrank_upperSL] at hdim
    have hSE_le : SE.card ≤ n * (n - 1) / 2 := by
      simpa [card_upperPairs] using Finset.card_le_card hSE
    have hSH_le : SH.card ≤ n - 1 := by
      simpa [Finset.card_fin] using Finset.card_le_univ SH
    have hcases : (SE.card + 1 = n * (n - 1) / 2 ∧ SH.card = n - 1) ∨
        (SE.card = n * (n - 1) / 2 ∧ SH.card + 1 = n - 1) := by omega
    rcases hcases with ⟨hSE_card, hSH_card⟩ | ⟨hSE_card, hSH_card⟩
    · left
      have hSH_univ : SH = Finset.univ :=
        Finset.eq_univ_of_card SH (by simpa [Fintype.card_fin] using hSH_card)
      have hsdiff : (upperPairs n \ SE).card = 1 := by
        have hsum := Finset.card_sdiff_add_card_eq_card hSE
        rw [card_upperPairs] at hsum
        omega
      obtain ⟨⟨a, b⟩, hp_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hp_mem : (a, b) ∈ upperPairs n \ SE := by rw [hp_eq]; exact Finset.mem_singleton_self _
      rw [Finset.mem_sdiff, mem_upperPairs_iff] at hp_mem
      dsimp only at hp_mem
      have hbound := card_le_of_not_mem_transClosed hSE hc hp_mem.1 hp_mem.2
      have hab_lt : a.val < b.val := hp_mem.1
      have hba_eq : b.val = a.val + 1 := by omega
      have hb_lt : b.val < n := b.isLt
      let i : Fin (n - 1) := ⟨a.val, by omega⟩
      have ha_eq : a = idxCast i := Fin.ext (by simp [idxCast_val, i])
      have hb_eq : b = idxSucc i := Fin.ext (by simp [idxSucc_val, i, hba_eq])
      have hSE_eq : SE = pairsWithoutE i := by
        ext p
        rw [mem_pairsWithoutE_iff]
        constructor
        · intro hp
          refine ⟨?_, mem_upperPairs_iff.mp (hSE hp)⟩
          intro hpeq
          rw [← ha_eq, ← hb_eq] at hpeq
          exact hp_mem.2 (hpeq ▸ hp)
        · rintro ⟨hne, hlt⟩
          by_contra hnot
          have hmem : p ∈ upperPairs n \ SE :=
            Finset.mem_sdiff.mpr ⟨mem_upperPairs_iff.mpr hlt, hnot⟩
          rw [hp_eq, Finset.mem_singleton] at hmem
          exact hne (hmem.trans (Prod.ext ha_eq hb_eq))
      refine ⟨i, ?_⟩
      rw [algWithoutE_def, mkStdRegular_eq_iff hSE (pairsWithoutE_subset_upperPairs i)]
      exact ⟨hSE_eq, hSH_univ⟩
    · right
      have hSE_eq : SE = upperPairs n :=
        Finset.eq_of_subset_of_card_le hSE (by rw [card_upperPairs]; omega)
      have hsdiff : ((Finset.univ : Finset (Fin (n - 1))) \ SH).card = 1 := by
        have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SH)
        rw [Finset.card_univ, Fintype.card_fin] at hsum
        omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hSH_eq : SH = Finset.univ.erase i := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hk hki
          subst hki
          have hi_mem : k ∈ (Finset.univ : Finset (Fin (n - 1))) \ SH := by
            rw [hi_eq]; exact Finset.mem_singleton_self _
          exact (Finset.mem_sdiff.mp hi_mem).2 hk
        · intro hki
          by_contra hk
          have hk_mem : k ∈ (Finset.univ : Finset (Fin (n - 1))) \ SH :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
          rw [hi_eq, Finset.mem_singleton] at hk_mem
          exact hki hk_mem
      refine ⟨i, ?_⟩
      rw [algWithoutH_def, mkStdRegular_eq_iff hSE (Finset.Subset.refl _)]
      exact ⟨hSE_eq, hSH_eq⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨isStdRegular_algWithoutE i, finrank_algWithoutE_add_one i⟩
    · exact ⟨isStdRegular_algWithoutH i, finrank_algWithoutH_add_one i⟩

/-- The finite set of all `n - 1` codimension-1 standard regular subalgebras `algWithoutE i`. -/
noncomputable def finsetCodimOneE (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact Finset.univ.image (@algWithoutE n)

@[simp]
lemma mem_finsetCodimOneE_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetCodimOneE n ↔ ∃ i : Fin (n - 1), L = algWithoutE i := by
  classical
  simp [finsetCodimOneE, eq_comm]

/-- There are exactly `n - 1` subalgebras of the form `algWithoutE i`. -/
theorem card_finsetCodimOneE (n : ℕ) : (finsetCodimOneE n).card = n - 1 := by
  classical
  rw [finsetCodimOneE, Finset.card_image_of_injective _ algWithoutE_injective,
    Finset.card_univ, Fintype.card_fin]

/-- The finite set of all `n - 1` codimension-1 standard regular subalgebras `algWithoutH i`. -/
noncomputable def finsetCodimOneH (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact Finset.univ.image (@algWithoutH n)

@[simp]
lemma mem_finsetCodimOneH_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetCodimOneH n ↔ ∃ i : Fin (n - 1), L = algWithoutH i := by
  classical
  simp [finsetCodimOneH, eq_comm]

/-- There are exactly `n - 1` subalgebras of the form `algWithoutH i`. -/
theorem card_finsetCodimOneH (n : ℕ) : (finsetCodimOneH n).card = n - 1 := by
  classical
  rw [finsetCodimOneH, Finset.card_image_of_injective _ algWithoutH_injective,
    Finset.card_univ, Fintype.card_fin]

/-- The two families `finsetCodimOneE n` and `finsetCodimOneH n` are disjoint. -/
theorem disjoint_finsetCodimOneE_finsetCodimOneH (n : ℕ) :
    Disjoint (finsetCodimOneE n) (finsetCodimOneH n) := by
  rw [Finset.disjoint_left]
  intro L hE hH
  obtain ⟨i, rfl⟩ := mem_finsetCodimOneE_iff.mp hE
  obtain ⟨j, heq⟩ := mem_finsetCodimOneH_iff.mp hH
  exact algWithoutE_ne_algWithoutH i j heq

/-- The finite set of all codimension-1 standard regular subalgebras of
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetCodimOne (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact finsetCodimOneE n ∪ finsetCodimOneH n

@[simp]
lemma mem_finsetCodimOne_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetCodimOne n ↔
      IsStdRegular L ∧ Module.finrank ℂ L + 1 = Module.finrank ℂ (upperSL n) := by
  classical
  rw [finsetCodimOne, Finset.mem_union, mem_finsetCodimOneE_iff, mem_finsetCodimOneH_iff,
    isStdRegular_codim_one_iff]

/-- Theorem `full classification` (count): there are exactly `2 * (n - 1)` codimension-1
standard regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$. -/
theorem card_finsetCodimOne (n : ℕ) : (finsetCodimOne n).card = 2 * (n - 1) := by
  classical
  rw [finsetCodimOne, Finset.card_union_of_disjoint (disjoint_finsetCodimOneE_finsetCodimOneH n),
    card_finsetCodimOneE, card_finsetCodimOneH]
  omega

/-- For `n ≥ 1`, there are `2 * n - 2` codimension-1 standard regular subalgebras. -/
theorem card_finsetCodimOne_eq {n : ℕ} (hn : 1 ≤ n) : (finsetCodimOne n).card = 2 * n - 2 := by
  rw [card_finsetCodimOne]
  omega

/-- Theorem `full classification` (separation): no subalgebra `algWithoutE i` is
$\mathrm{SL}(n, \mathbb C)$-conjugate to any subalgebra `algWithoutH j`, because their nilpotent
dimensions differ by 1. -/
theorem not_isSLConjugate_algWithoutE_algWithoutH {n : ℕ} (i j : Fin (n - 1)) :
    ¬ IsSLConjugate (algWithoutE i) (algWithoutH j) := by
  intro hconj
  have hdim := hconj.nilpotentDim_eq (algWithoutE_le_upperSL i) (algWithoutH_le_upperSL j)
  rw [nilpotentDim_algWithoutE, nilpotentDim_algWithoutH] at hdim
  have hpos := card_pairsWithoutE_add_one i
  omega

/-- No subalgebra `algWithoutH i` is $\mathrm{SL}(n, \mathbb C)$-conjugate to any
`algWithoutE j`. -/
theorem not_isSLConjugate_algWithoutH_algWithoutE {n : ℕ} (i j : Fin (n - 1)) :
    ¬ IsSLConjugate (algWithoutH i) (algWithoutE j) :=
  fun h ↦ not_isSLConjugate_algWithoutE_algWithoutH j i h.symm

/-! ### Corollary `L_i lemma`, Lemma `conjugacy for h_i`, and complete classification -/

/-- Corollary `L_i lemma`: the subalgebras `algWithoutE i` lie in pairwise distinct
$\mathrm{SL}(n, \mathbb C)$-conjugacy classes. -/
theorem isSLConjugate_algWithoutE_iff {n : ℕ} (i j : Fin (n - 1)) :
    IsSLConjugate (algWithoutE i) (algWithoutE j) ↔ i = j := by
  constructor
  · intro hconj
    have hnil := hconj.nilpotentPart (algWithoutE_le_upperSL i) (algWithoutE_le_upperSL j)
    rw [nilpotentPart_algWithoutE, nilpotentPart_algWithoutE] at hnil
    exact (isSLConjugate_nilpWithoutE_iff i j).mp hnil
  · rintro rfl
    exact IsSLConjugate.refl _

/-- Lemma `conjugacy for h_i`: the subalgebras `algWithoutH i` lie in pairwise distinct
$\mathrm{SL}(n, \mathbb C)$-conjugacy classes. -/
theorem isSLConjugate_algWithoutH_iff {n : ℕ} (i j : Fin (n - 1)) :
    IsSLConjugate (algWithoutH i) (algWithoutH j) ↔ i = j := by
  rw [algWithoutH_def, algWithoutH_def, isSLConjugate_mkStdRegular_full_iff]
  constructor
  · intro heq
    by_contra hne
    have hmem : j ∈ (Finset.univ : Finset (Fin (n - 1))).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
    rw [heq] at hmem
    exact (Finset.notMem_erase j Finset.univ) hmem
  · rintro rfl
    rfl

/-- Setoid of $\mathrm{SL}(n, \mathbb C)$-conjugacy on Lie subalgebras of
$\mathfrak{sl}(n, \mathbb C)$. -/
def slConjSetoid (n : ℕ) : Setoid (LieSubalgebra ℂ (sl (Fin n) ℂ)) where
  r := IsSLConjugate
  iseqv := ⟨IsSLConjugate.refl, IsSLConjugate.symm, IsSLConjugate.trans⟩

@[simp]
lemma slConjSetoid_r_iff {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    (slConjSetoid n).r L M ↔ IsSLConjugate L M := by rfl

lemma quotient_mk_slConjSetoid_eq_iff {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    Quotient.mk (slConjSetoid n) L = Quotient.mk (slConjSetoid n) M ↔ IsSLConjugate L M :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Theorem `complete class of one less than full` (singleton conjugacy classes): two
codimension-1 standard regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$ are
$\mathrm{SL}(n, \mathbb C)$-conjugate if and only if they are equal. -/
theorem codimOne_conjugacy_classification {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : IsStdRegular L ∧ Module.finrank ℂ L + 1 = Module.finrank ℂ (upperSL n))
    (hM : IsStdRegular M ∧ Module.finrank ℂ M + 1 = Module.finrank ℂ (upperSL n)) :
    IsSLConjugate L M ↔ L = M := by
  constructor
  · intro hconj
    rcases (isStdRegular_codim_one_iff L).mp hL with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases (isStdRegular_codim_one_iff M).mp hM with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [(isSLConjugate_algWithoutE_iff i j).mp hconj]
    · exact absurd hconj (not_isSLConjugate_algWithoutE_algWithoutH i j)
    · exact absurd hconj (not_isSLConjugate_algWithoutH_algWithoutE i j)
    · rw [(isSLConjugate_algWithoutH_iff i j).mp hconj]
  · rintro rfl
    exact IsSLConjugate.refl _

/-- The finite set of $\mathrm{SL}(n, \mathbb C)$-conjugacy classes of codimension-1 standard
regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetCodimOneClasses (n : ℕ) : Finset (Quotient (slConjSetoid n)) := by
  classical
  exact (finsetCodimOne n).image (Quotient.mk (slConjSetoid n))

/-- The finite set of $\mathrm{SL}(n, \mathbb C)$-conjugacy classes of codimension-1 standard
regular subalgebras has exact cardinality `2 * (n - 1)`. -/
theorem card_codimOne_conjugacyClasses (n : ℕ) :
    (finsetCodimOneClasses n).card = 2 * (n - 1) := by
  classical
  have hinj : Set.InjOn (Quotient.mk (slConjSetoid n)) (finsetCodimOne n : Set _) := by
    intro L hL M hM heq
    have hL' := mem_finsetCodimOne_iff.mp hL
    have hM' := mem_finsetCodimOne_iff.mp hM
    have hconj : IsSLConjugate L M := Quotient.exact (s := slConjSetoid n) heq
    exact (codimOne_conjugacy_classification hL' hM').mp hconj
  rw [finsetCodimOneClasses, Finset.card_image_of_injOn hinj, card_finsetCodimOne]

/-- For `n ≥ 1`, the number of $\mathrm{SL}(n, \mathbb C)$-conjugacy classes of codimension-1
standard regular subalgebras is `2 * n - 2`. -/
theorem card_codimOne_conjugacyClasses_eq {n : ℕ} (hn : 1 ≤ n) :
    (finsetCodimOneClasses n).card = 2 * n - 2 := by
  rw [card_codimOne_conjugacyClasses]
  omega

/-- Theorem `complete class of one less than full` (summary): complete enumeration into the two
disjoint families of size `n - 1` (total `2 * (n - 1)`), with every codimension-1 standard regular
subalgebra forming a singleton $\mathrm{SL}(n, \mathbb C)$-conjugacy class. -/
theorem codimOne_complete_classification (n : ℕ) :
    (finsetCodimOneE n).card = n - 1 ∧
    (finsetCodimOneH n).card = n - 1 ∧
    Disjoint (finsetCodimOneE n) (finsetCodimOneH n) ∧
    (finsetCodimOne n).card = 2 * (n - 1) ∧
    (∀ L ∈ finsetCodimOne n, ∀ M ∈ finsetCodimOne n, IsSLConjugate L M ↔ L = M) :=
  ⟨card_finsetCodimOneE n,
   card_finsetCodimOneH n,
   disjoint_finsetCodimOneE_finsetCodimOneH n,
   card_finsetCodimOne n,
   fun _ hL _ hM ↦
     codimOne_conjugacy_classification (mem_finsetCodimOne_iff.mp hL)
       (mem_finsetCodimOne_iff.mp hM)⟩

end

end Papers.arxiv_2406_17833
