module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Skew circuits and
   circumference in a binary matroid", arXiv:2406.13861, https://arxiv.org/abs/2406.13861.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnavoidableTrace
public import PaperLib.Order.UpperLower.Dilworth
public import Papers.arxiv_2406_13861.MinorReduction

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Unavoidable Submatrix Types, Different-Type Forcing, and Chord Matrix Alignment

This module formalizes Subsection 4.1, Section 5, and Subsection 6.1 (through Observation 6.3) of
Sean McGuinness, *Skew circuits and circumference in a binary matroid* (`arXiv:2406.13861`).
Building on the Balogh–Bollobás unavoidable `(0, 1)`-submatrix theorem and Dilworth's
chain-partition theorem, it constructs the chord incidence matrices $A_1$, $A_2$, and $A$ of a
`ReducedChordSystem`, extracts structured submatrices $B_1$ and $B_2$, proves that $B_1$ and $B_2$
must have distinct canonical types when $k$ is even and no $k$-chord sum forms a circuit with $C_1$,
aligns rows and columns simultaneously to force $B_1' = T_q$ and $B_2' \in \{I_q, I_q^c\}$, and
flips fundamental chords by $C_2$ when $B_2' = I_q^c$ to obtain a reduced subsystem with
$B_1' = T_q$ and $B_2' = I_q$.

## Main declarations

- Canonical matrix types and Balogh–Bollobás threshold: `baloghBollobasBeta`,
  `CanonicalMatrixType`, `CanonicalMatrixType.matrix`, `theorem_balogh_bollobas`.
- Singleton chord flipping, incidence matrices, and two-stage extraction:
  `ReducedChordSystem.isCircuit_D_symmDiff_C₁`, `ReducedChordSystem.isCircuit_D_symmDiff_C₂`,
  `ReducedChordSystem.flipChordsC₂`, `ReducedChordSystem.chordMatrix₁`,
  `ReducedChordSystem.chordMatrix₂`, `ReducedChordSystem.chordMatrix`, `HasSubmatrixType₁`,
  `HasSubmatrixType₂`, `extract_two_stage_matrices`.
- Exclusion of equal canonical matrix types: `claim_same_type_imp_lowerTri`,
  `claim_different_types`.
- Simultaneous row/column alignment, canonical type pin-down, and reduction to $(T_q, I_q)$:
  `align_different_types`, `obs_B₁_lowerTri_B₂_id_or_complId`, `obs_D_C₂_and_D_C₁_C₂_circuits`,
  `isCircuit_symmDiff_C₂_of_hasSubmatrixType₂_id`,
  `isCircuit_symmDiff_C₁_C₂_of_hasSubmatrixType₂_id`, `obs_reduce_to_lowerTri_and_id`,
  `exists_lowerTri_id_subsystem`.

## Source correspondence

In `CircuitIntersectSubmit4.tex` (`arXiv:2406.13861`):

- Subsection 4.1 definitions & `\label{the-BalBol}` (lines 628–645): `baloghBollobasBeta`,
  `CanonicalMatrixType`, `CanonicalMatrixType.matrix`, `theorem_balogh_bollobas`.
- Subsection 4.1.1 chord matrices & two-stage extraction (lines 646–653):
  `ReducedChordSystem.chordMatrix₁`, `ReducedChordSystem.chordMatrix₂`,
  `ReducedChordSystem.chordMatrix`, `HasSubmatrixType₁`, `HasSubmatrixType₂`,
  `extract_two_stage_matrices`.
- `\label{nona-B1=B2}` (lines 706–731): `claim_same_type_imp_lowerTri`.
- `\label{nona-difftype}` (lines 735–782): `claim_different_types`.
- Section 6 opening alignment (line 839): `align_different_types`.
- `\label{obs5.5}` (lines 864–874): `obs_B₁_lowerTri_B₂_id_or_complId`.
- `\label{obs6}` (lines 876–885): `obs_D_C₂_and_D_C₁_C₂_circuits`,
  `isCircuit_symmDiff_C₁_C₂_of_hasSubmatrixType₂_id`.
- `\label{obs6.1}` (lines 887–892): `ReducedChordSystem.isCircuit_D_symmDiff_C₁`,
  `ReducedChordSystem.isCircuit_D_symmDiff_C₂`, `ReducedChordSystem.flipChordsC₂`,
  `obs_reduce_to_lowerTri_and_id`, `exists_lowerTri_id_subsystem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_13861

open Set Matroid

/-! ### 1. Canonical Matrix Types and Balogh–Bollobás Unavoidable Submatrices -/

section CanonicalMatrices

/-- The Balogh–Bollobás threshold function $\beta(i) = (2i)^{2^i}$. -/
def baloghBollobasBeta (i : ℕ) : ℕ :=
  (2 * i) ^ (2 ^ i)

/-- Unfolded definition of `baloghBollobasBeta`. -/
lemma baloghBollobasBeta_def (i : ℕ) : baloghBollobasBeta i = (2 * i) ^ (2 ^ i) := by rfl

/-- Positivity of `baloghBollobasBeta i` for `1 ≤ i`. -/
lemma pos_baloghBollobasBeta {i : ℕ} (hi : 1 ≤ i) : 1 ≤ baloghBollobasBeta i := by
  rw [baloghBollobasBeta_def]
  exact Nat.one_le_pow _ _ (by omega)

/-- For `1 ≤ i`, `i ≤ baloghBollobasBeta i`. -/
lemma le_baloghBollobasBeta {i : ℕ} (hi : 1 ≤ i) : i ≤ baloghBollobasBeta i := by
  rw [baloghBollobasBeta_def]
  have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  calc
    i ≤ 2 * i := by omega
    _ = (2 * i) ^ 1 := (pow_one _).symm
    _ ≤ (2 * i) ^ (2 ^ i) := Nat.pow_le_pow_right (by omega) hpow

/-- Monotonicity of `baloghBollobasBeta`. -/
lemma baloghBollobasBeta_mono : Monotone baloghBollobasBeta := by
  intro i j hij
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
  · simp [baloghBollobasBeta_def]
  · rw [baloghBollobasBeta_def, baloghBollobasBeta_def]
    calc
      (2 * i) ^ (2 ^ i) ≤ (2 * j) ^ (2 ^ i) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * j) ^ (2 ^ j) :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hij)

/-- The three canonical square `(0, 1)`-matrix families in the Balogh–Bollobás theorem: the
identity matrix $I_\ell$, its `(0, 1)`-complement $I_\ell^c$, and the lower-triangular ones matrix
$T_\ell$. -/
inductive CanonicalMatrixType
  /-- The identity matrix family $I_\ell$. -/
  | id
  /-- The complemented identity matrix family $I_\ell^c$. -/
  | complId
  /-- The lower-triangular ones matrix family $T_\ell$. -/
  | lowerTri
  deriving DecidableEq

/-- Realization of a `CanonicalMatrixType` as an `ℓ × ℓ` `(0, 1)`-matrix over `ℕ`. -/
def CanonicalMatrixType.matrix (τ : CanonicalMatrixType) (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℕ :=
  match τ with
  | .id => 1
  | .complId => Matrix.complOne ℓ
  | .lowerTri => Matrix.lowerTriOne ℓ

/-- Unfolded definition of `CanonicalMatrixType.matrix`. -/
lemma CanonicalMatrixType.matrix_def (τ : CanonicalMatrixType) (ℓ : ℕ) :
    τ.matrix ℓ =
      match τ with
      | .id => 1
      | .complId => Matrix.complOne ℓ
      | .lowerTri => Matrix.lowerTriOne ℓ := by rfl

@[simp]
lemma CanonicalMatrixType.matrix_id (ℓ : ℕ) :
    CanonicalMatrixType.id.matrix ℓ = 1 := by rfl

@[simp]
lemma CanonicalMatrixType.matrix_complId (ℓ : ℕ) :
    CanonicalMatrixType.complId.matrix ℓ = Matrix.complOne ℓ := by rfl

@[simp]
lemma CanonicalMatrixType.matrix_lowerTri (ℓ : ℕ) :
    CanonicalMatrixType.lowerTri.matrix ℓ = Matrix.lowerTriOne ℓ := by rfl

lemma CanonicalMatrixType.matrix_id_eq_one_iff {ℓ : ℕ} (i j : Fin ℓ) :
    CanonicalMatrixType.id.matrix ℓ i j = 1 ↔ i = j := by
  by_cases h : i = j <;> simp [h]

lemma CanonicalMatrixType.matrix_complId_eq_one_iff {ℓ : ℕ} (i j : Fin ℓ) :
    CanonicalMatrixType.complId.matrix ℓ i j = 1 ↔ i ≠ j := by
  by_cases h : i = j <;> simp [h]

lemma CanonicalMatrixType.matrix_lowerTri_eq_one_iff {ℓ : ℕ} (i j : Fin ℓ) :
    CanonicalMatrixType.lowerTri.matrix ℓ i j = 1 ↔ j ≤ i := by
  by_cases h : j ≤ i <;> simp [h]

/-- Every canonical matrix `τ.matrix ℓ` has entries in `{0, 1}`. -/
lemma CanonicalMatrixType.hasZeroOneEntries (τ : CanonicalMatrixType) (ℓ : ℕ) :
    (τ.matrix ℓ).HasZeroOneEntries := by
  cases τ with
  | id => exact Matrix.hasZeroOneEntries_one
  | complId => exact Matrix.hasZeroOneEntries_complOne ℓ
  | lowerTri => exact Matrix.hasZeroOneEntries_lowerTriOne ℓ

/-- Every canonical matrix `τ.matrix ℓ` has pairwise distinct rows. -/
lemma CanonicalMatrixType.isSimpleRows (τ : CanonicalMatrixType) (ℓ : ℕ) :
    (τ.matrix ℓ).IsSimpleRows := by
  cases τ with
  | id => exact Matrix.isSimpleRows_one
  | complId => exact Matrix.isSimpleRows_complOne ℓ
  | lowerTri => exact Matrix.isSimpleRows_lowerTriOne ℓ

/-- Balogh–Bollobás unavoidable configuration theorem in canonical-type form: every simple `m × n`
`(0, 1)`-matrix over `ℕ` with `1 ≤ ℓ` and `baloghBollobasBeta ℓ ≤ m` contains `τ.matrix ℓ` as a
configuration for some `τ : CanonicalMatrixType`. -/
theorem theorem_balogh_bollobas {m n ℓ : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : A.HasZeroOneEntries) (hsimple : A.IsSimpleRows) (hℓ : 1 ≤ ℓ)
    (hm : baloghBollobasBeta ℓ ≤ m) :
    ∃ τ : CanonicalMatrixType, Matrix.HasConfig (τ.matrix ℓ) A := by
  rw [baloghBollobasBeta_def] at hm
  rcases Matrix.baloghBollobas_unavoidable h01 hsimple hℓ hm with h | h | h
  · exact ⟨.id, h⟩
  · exact ⟨.complId, h⟩
  · exact ⟨.lowerTri, h⟩

end CanonicalMatrices

/-! ### 2. Singleton Chord Flipping, Incidence Matrices, and Two-Stage Extraction -/

section ChordMatrices

namespace ReducedChordSystem

variable {α : Type*} {t : ℕ} (S : ReducedChordSystem α t)

/-- For every single chord index `i : Fin t`, `symmDiff (S.D i) S.C₁` is a circuit of `S.N`. -/
theorem isCircuit_D_symmDiff_C₁ (i : Fin t) :
    S.N.IsCircuit (symmDiff (S.D i) S.C₁) := by
  by_contra hnc
  rw [← S.cycleD_singleton i] at hnc
  obtain ⟨I₁, I₂, hdj, hu, hne₁, hne₂, -⟩ :=
    lemma_noncircuit_C₁ S (Finset.singleton_nonempty i) hnc
  have hc1 : 1 ≤ I₁.card := Finset.one_le_card.mpr hne₁
  have hc2 : 1 ≤ I₂.card := Finset.one_le_card.mpr hne₂
  have hsum : I₁.card + I₂.card = 1 := by
    rw [← Finset.card_union_of_disjoint hdj, hu, Finset.card_singleton]
  omega

/-- For every single chord index `i : Fin t`, `symmDiff (S.D i) S.C₂` is a circuit of `S.N`. -/
theorem isCircuit_D_symmDiff_C₂ (i : Fin t) :
    S.N.IsCircuit (symmDiff (S.D i) S.C₂) := by
  simpa using S.swapCircuits.isCircuit_D_symmDiff_C₁ i

/-- Simultaneous replacement of every fundamental chord `S.D i` by the circuit
`symmDiff (S.D i) S.C₂`, preserving `S.N`, `S.C₁`, `S.C₂`, `S.x`, and `S.partD₁` while
complementing singleton intersections `S.partD₂ {i}` inside `S.C₂`. -/
def flipChordsC₂ : ReducedChordSystem α t :=
  S.replaceAllChords (fun i ↦ symmDiff (S.D i) S.C₂) S.isCircuit_D_symmDiff_C₂
    (fun i ↦ Or.inl ⟨S.mem_D i,
      fun hC₂ ↦ S.disjoint_C₂_setX.le_bot ⟨hC₂, S.mem_setX_iff.mpr ⟨i, rfl⟩⟩⟩)
    (fun i ↦ symmDiff_subset_union.trans (union_subset (S.D_subset i)
      (subset_union_right.trans (subset_insert (S.x i) _))))

/-- Unfolded definition of `ReducedChordSystem.flipChordsC₂`. -/
lemma flipChordsC₂_def :
    S.flipChordsC₂ = S.replaceAllChords (fun i ↦ symmDiff (S.D i) S.C₂) S.isCircuit_D_symmDiff_C₂
      (fun i ↦ Or.inl ⟨S.mem_D i,
        fun hC₂ ↦ S.disjoint_C₂_setX.le_bot ⟨hC₂, S.mem_setX_iff.mpr ⟨i, rfl⟩⟩⟩)
      (fun i ↦ symmDiff_subset_union.trans (union_subset (S.D_subset i)
        (subset_union_right.trans (subset_insert (S.x i) _)))) := by rfl

@[simp]
lemma flipChordsC₂_N : S.flipChordsC₂.N = S.N := by
  rw [flipChordsC₂_def]
  exact S.replaceAllChords_N _ _ _ _

@[simp]
lemma flipChordsC₂_C₁ : S.flipChordsC₂.C₁ = S.C₁ := by
  rw [flipChordsC₂_def]
  exact S.replaceAllChords_C₁ _ _ _ _

@[simp]
lemma flipChordsC₂_C₂ : S.flipChordsC₂.C₂ = S.C₂ := by
  rw [flipChordsC₂_def]
  exact S.replaceAllChords_C₂ _ _ _ _

@[simp]
lemma flipChordsC₂_x : S.flipChordsC₂.x = S.x := by
  rw [flipChordsC₂_def]
  exact S.replaceAllChords_x _ _ _ _

@[simp]
lemma flipChordsC₂_D (i : Fin t) : S.flipChordsC₂.D i = symmDiff (S.D i) S.C₂ := by
  rw [flipChordsC₂_def]
  exact S.replaceAllChords_D _ _ _ _ i

/-- Parity formula for `S.flipChordsC₂.cycleD I`. -/
lemma flipChordsC₂_cycleD (I : Finset (Fin t)) :
    S.flipChordsC₂.cycleD I =
      if Even I.card then S.cycleD I else symmDiff (S.cycleD I) S.C₂ := by
  rw [flipChordsC₂_def]
  exact S.replaceAllChords_cycleD_symmDiff S.C₂ _ _ _ I

@[simp]
lemma flipChordsC₂_partD₁ (I : Finset (Fin t)) :
    S.flipChordsC₂.partD₁ I = S.partD₁ I := by
  rw [partD₁_def, partD₁_def, flipChordsC₂_cycleD, flipChordsC₂_C₁]
  split_ifs with hev
  · rfl
  · ext e
    simp only [mem_inter_iff, mem_symmDiff]
    refine ⟨fun ⟨h, heC₁⟩ ↦ ⟨?_, heC₁⟩, fun ⟨heD, heC₁⟩ ↦ ⟨Or.inl ⟨heD, ?_⟩, heC₁⟩⟩
    · exact h.elim And.left fun ⟨heC₂, _⟩ ↦ False.elim (S.disjoint_circuits.le_bot ⟨heC₁, heC₂⟩)
    · exact fun heC₂ ↦ S.disjoint_circuits.le_bot ⟨heC₁, heC₂⟩

/-- Complemented singleton second chord part after flipping every chord across `C₂`. -/
lemma flipChordsC₂_partD₂_singleton (i : Fin t) :
    S.flipChordsC₂.partD₂ {i} = S.C₂ \ S.partD₂ {i} := by
  rw [partD₂_singleton, partD₂_singleton, flipChordsC₂_C₂, flipChordsC₂_D]
  ext e
  simp only [mem_inter_iff, mem_symmDiff, mem_sdiff]
  tauto

/-- First chord incidence `(0, 1)`-matrix $A_1$ (`p × n₁`) of `S` with respect to an enumeration
`e₁ : Fin n₁ ≃ S.C₁`, having entry `1` at `(i, j)` iff `(e₁ j : α) ∈ S.partD₁ {i}`. -/
noncomputable def chordMatrix₁ {n₁ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) : Matrix (Fin t) (Fin n₁) ℕ :=
  Matrix.of fun i j ↦ by classical exact if (e₁ j : α) ∈ S.partD₁ {i} then 1 else 0

/-- Unfolded definition of `ReducedChordSystem.chordMatrix₁`. -/
lemma chordMatrix₁_def {n₁ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) :
    S.chordMatrix₁ e₁ =
      Matrix.of fun i j ↦ by classical exact if (e₁ j : α) ∈ S.partD₁ {i} then 1 else 0 := by rfl

lemma chordMatrix₁_eq_one_iff {n₁ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) (i : Fin t) (j : Fin n₁) :
    S.chordMatrix₁ e₁ i j = 1 ↔ (e₁ j : α) ∈ S.partD₁ {i} := by
  rw [chordMatrix₁_def, Matrix.of_apply]
  simp

/-- `S.chordMatrix₁ e₁` has entries in `{0, 1}`. -/
lemma hasZeroOneEntries_chordMatrix₁ {n₁ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) :
    (S.chordMatrix₁ e₁).HasZeroOneEntries := by
  rw [Matrix.hasZeroOneEntries_iff]
  intro i j
  rw [chordMatrix₁_def, Matrix.of_apply]
  split_ifs <;> simp

/-- `S.chordMatrix₁ e₁` is a simple matrix (no repeated rows). -/
lemma isSimpleRows_chordMatrix₁ {n₁ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) :
    (S.chordMatrix₁ e₁).IsSimpleRows := by
  rw [Matrix.isSimpleRows_iff]
  intro i₁ i₂ hrow
  apply Finset.singleton_injective (S.partD₁_injective ?_)
  ext x
  by_cases hx : x ∈ S.C₁
  · let j : Fin n₁ := e₁.symm ⟨x, hx⟩
    have hj : (e₁ j : α) = x := congrArg Subtype.val (e₁.apply_symm_apply ⟨x, hx⟩)
    rw [← hj, ← S.chordMatrix₁_eq_one_iff e₁ i₁ j, ← S.chordMatrix₁_eq_one_iff e₁ i₂ j,
      congrFun hrow j]
  · exact iff_of_false (fun h ↦ hx (S.partD₁_subset _ h)) (fun h ↦ hx (S.partD₁_subset _ h))

/-- Second chord incidence `(0, 1)`-matrix $A_2$ (`p × n₂`) of `S` with respect to an enumeration
`e₂ : Fin n₂ ≃ S.C₂`, having entry `1` at `(i, j)` iff `(e₂ j : α) ∈ S.partD₂ {i}`. -/
noncomputable def chordMatrix₂ {n₂ : ℕ} (e₂ : Fin n₂ ≃ S.C₂) : Matrix (Fin t) (Fin n₂) ℕ :=
  Matrix.of fun i j ↦ by classical exact if (e₂ j : α) ∈ S.partD₂ {i} then 1 else 0

/-- Unfolded definition of `ReducedChordSystem.chordMatrix₂`. -/
lemma chordMatrix₂_def {n₂ : ℕ} (e₂ : Fin n₂ ≃ S.C₂) :
    S.chordMatrix₂ e₂ =
      Matrix.of fun i j ↦ by classical exact if (e₂ j : α) ∈ S.partD₂ {i} then 1 else 0 := by rfl

lemma chordMatrix₂_eq_one_iff {n₂ : ℕ} (e₂ : Fin n₂ ≃ S.C₂) (i : Fin t) (j : Fin n₂) :
    S.chordMatrix₂ e₂ i j = 1 ↔ (e₂ j : α) ∈ S.partD₂ {i} := by
  rw [chordMatrix₂_def, Matrix.of_apply]
  simp

/-- `S.chordMatrix₂ e₂` has entries in `{0, 1}`. -/
lemma hasZeroOneEntries_chordMatrix₂ {n₂ : ℕ} (e₂ : Fin n₂ ≃ S.C₂) :
    (S.chordMatrix₂ e₂).HasZeroOneEntries := by
  rw [Matrix.hasZeroOneEntries_iff]
  intro i j
  rw [chordMatrix₂_def, Matrix.of_apply]
  split_ifs <;> simp

/-- `S.chordMatrix₂ e₂` is a simple matrix (no repeated rows). -/
lemma isSimpleRows_chordMatrix₂ {n₂ : ℕ} (e₂ : Fin n₂ ≃ S.C₂) :
    (S.chordMatrix₂ e₂).IsSimpleRows := by
  rw [Matrix.isSimpleRows_iff]
  intro i₁ i₂ hrow
  apply Finset.singleton_injective (S.partD₂_injective ?_)
  ext x
  by_cases hx : x ∈ S.C₂
  · let j : Fin n₂ := e₂.symm ⟨x, hx⟩
    have hj : (e₂ j : α) = x := congrArg Subtype.val (e₂.apply_symm_apply ⟨x, hx⟩)
    rw [← hj, ← S.chordMatrix₂_eq_one_iff e₂ i₁ j, ← S.chordMatrix₂_eq_one_iff e₂ i₂ j,
      congrFun hrow j]
  · exact iff_of_false (fun h ↦ hx (S.partD₂_subset _ h)) (fun h ↦ hx (S.partD₂_subset _ h))

/-- Concatenated chord incidence `(0, 1)`-matrix $A = [A_1 \mid A_2]$ (`t × (n₁ + n₂)`) whose first
`n₁` columns form `S.chordMatrix₁ e₁` and last `n₂` columns form `S.chordMatrix₂ e₂`. -/
noncomputable def chordMatrix {n₁ n₂ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) (e₂ : Fin n₂ ≃ S.C₂) :
    Matrix (Fin t) (Fin (n₁ + n₂)) ℕ :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm j with
    | Sum.inl j₁ => S.chordMatrix₁ e₁ i j₁
    | Sum.inr j₂ => S.chordMatrix₂ e₂ i j₂

/-- Unfolded definition of `ReducedChordSystem.chordMatrix`. -/
lemma chordMatrix_def {n₁ n₂ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) (e₂ : Fin n₂ ≃ S.C₂) :
    S.chordMatrix e₁ e₂ =
      Matrix.of fun i j ↦
        match finSumFinEquiv.symm j with
        | Sum.inl j₁ => S.chordMatrix₁ e₁ i j₁
        | Sum.inr j₂ => S.chordMatrix₂ e₂ i j₂ := by rfl

@[simp]
lemma chordMatrix_submatrix_castAdd {n₁ n₂ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) (e₂ : Fin n₂ ≃ S.C₂) :
    (S.chordMatrix e₁ e₂).submatrix id (Fin.castAdd n₂) = S.chordMatrix₁ e₁ := by
  ext i j₁
  rw [Matrix.submatrix_apply, id_eq, chordMatrix_def, Matrix.of_apply, ← finSumFinEquiv_apply_left,
    Equiv.symm_apply_apply]

@[simp]
lemma chordMatrix_submatrix_natAdd {n₁ n₂ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) (e₂ : Fin n₂ ≃ S.C₂) :
    (S.chordMatrix e₁ e₂).submatrix id (Fin.natAdd n₁) = S.chordMatrix₂ e₂ := by
  ext i j₂
  rw [Matrix.submatrix_apply, id_eq, chordMatrix_def, Matrix.of_apply, ← finSumFinEquiv_apply_right,
    Equiv.symm_apply_apply]

/-- `S.chordMatrix e₁ e₂` has entries in `{0, 1}`. -/
lemma hasZeroOneEntries_chordMatrix {n₁ n₂ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) (e₂ : Fin n₂ ≃ S.C₂) :
    (S.chordMatrix e₁ e₂).HasZeroOneEntries := by
  rw [Matrix.hasZeroOneEntries_iff]
  intro i j
  rw [chordMatrix_def, Matrix.of_apply]
  rcases finSumFinEquiv.symm j with j₁ | j₂
  · exact Matrix.hasZeroOneEntries_iff.mp (S.hasZeroOneEntries_chordMatrix₁ e₁) i j₁
  · exact Matrix.hasZeroOneEntries_iff.mp (S.hasZeroOneEntries_chordMatrix₂ e₂) i j₂

/-- `S.chordMatrix e₁ e₂` is a simple matrix (no repeated rows). -/
lemma isSimpleRows_chordMatrix {n₁ n₂ : ℕ} (e₁ : Fin n₁ ≃ S.C₁) (e₂ : Fin n₂ ≃ S.C₂) :
    (S.chordMatrix e₁ e₂).IsSimpleRows := by
  rw [Matrix.isSimpleRows_iff]
  intro i₁ i₂ hrow
  apply Matrix.isSimpleRows_iff.mp (S.isSimpleRows_chordMatrix₁ e₁)
  funext j₁
  rw [← S.chordMatrix_submatrix_castAdd e₁ e₂]
  exact congrFun (congrArg (fun r ↦ fun j ↦ r (Fin.castAdd n₂ j)) hrow) j₁

end ReducedChordSystem

/-- `HasSubmatrixType₁ S τ e₁` asserts that `e₁ : Fin m ↪ α` selects `m` distinct elements of
`S.C₁` on which the singleton chord intersections `S.partD₁ {i}` realize the canonical `m × m`
matrix `τ.matrix m`. -/
def HasSubmatrixType₁ {α : Type*} {m : ℕ} (S : ReducedChordSystem α m)
    (τ : CanonicalMatrixType) (e₁ : Fin m ↪ α) : Prop :=
  Set.range e₁ ⊆ S.C₁ ∧ ∀ i j : Fin m, e₁ j ∈ S.partD₁ {i} ↔ τ.matrix m i j = 1

/-- Unfolded definition of `HasSubmatrixType₁`. -/
lemma hasSubmatrixType₁_def {α : Type*} {m : ℕ} (S : ReducedChordSystem α m)
    (τ : CanonicalMatrixType) (e₁ : Fin m ↪ α) :
    HasSubmatrixType₁ S τ e₁ ↔
      (Set.range e₁ ⊆ S.C₁ ∧ ∀ i j : Fin m, e₁ j ∈ S.partD₁ {i} ↔ τ.matrix m i j = 1) :=
  Iff.rfl

/-- `HasSubmatrixType₂ S τ e₂` asserts that `e₂ : Fin m ↪ α` selects `m` distinct elements of
`S.C₂` on which the singleton chord intersections `S.partD₂ {i}` realize the canonical `m × m`
matrix `τ.matrix m`. -/
def HasSubmatrixType₂ {α : Type*} {m : ℕ} (S : ReducedChordSystem α m)
    (τ : CanonicalMatrixType) (e₂ : Fin m ↪ α) : Prop :=
  Set.range e₂ ⊆ S.C₂ ∧ ∀ i j : Fin m, e₂ j ∈ S.partD₂ {i} ↔ τ.matrix m i j = 1

/-- Unfolded definition of `HasSubmatrixType₂`. -/
lemma hasSubmatrixType₂_def {α : Type*} {m : ℕ} (S : ReducedChordSystem α m)
    (τ : CanonicalMatrixType) (e₂ : Fin m ↪ α) :
    HasSubmatrixType₂ S τ e₂ ↔
      (Set.range e₂ ⊆ S.C₂ ∧ ∀ i j : Fin m, e₂ j ∈ S.partD₂ {i} ↔ τ.matrix m i j = 1) :=
  Iff.rfl

/-- Every column element of a `HasSubmatrixType₁` witness lies in `S.C₁`. -/
lemma HasSubmatrixType₁.mem_C₁ {α : Type*} {m : ℕ} {S : ReducedChordSystem α m}
    {τ : CanonicalMatrixType} {e₁ : Fin m ↪ α} (h : HasSubmatrixType₁ S τ e₁) (j : Fin m) :
    e₁ j ∈ S.C₁ :=
  h.1 (mem_range_self j)

/-- Every column element of a `HasSubmatrixType₂` witness lies in `S.C₂`. -/
lemma HasSubmatrixType₂.mem_C₂ {α : Type*} {m : ℕ} {S : ReducedChordSystem α m}
    {τ : CanonicalMatrixType} {e₂ : Fin m ↪ α} (h : HasSubmatrixType₂ S τ e₂) (j : Fin m) :
    e₂ j ∈ S.C₂ :=
  h.1 (mem_range_self j)

@[simp]
lemma hasSubmatrixType₁_swapCircuits_iff {α : Type*} {m : ℕ} (S : ReducedChordSystem α m)
    (τ : CanonicalMatrixType) (e : Fin m ↪ α) :
    HasSubmatrixType₁ S.swapCircuits τ e ↔ HasSubmatrixType₂ S τ e := by
  simp [hasSubmatrixType₁_def, hasSubmatrixType₂_def]

@[simp]
lemma hasSubmatrixType₂_swapCircuits_iff {α : Type*} {m : ℕ} (S : ReducedChordSystem α m)
    (τ : CanonicalMatrixType) (e : Fin m ↪ α) :
    HasSubmatrixType₂ S.swapCircuits τ e ↔ HasSubmatrixType₁ S τ e := by
  simp [hasSubmatrixType₁_def, hasSubmatrixType₂_def]

/-- Restriction of `HasSubmatrixType₁ S .id e₁` along any chord-index embedding `f`. -/
theorem HasSubmatrixType₁.subminor_id {α : Type*} {q q' : ℕ} {S : ReducedChordSystem α q}
    {e₁ : Fin q ↪ α} (h : HasSubmatrixType₁ S .id e₁) (f : Fin q' ↪ Fin q) :
    HasSubmatrixType₁ (S.subminor f) .id (f.trans e₁) := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [S.subminor_C₁]
    rintro _ ⟨j, rfl⟩
    exact h.mem_C₁ (f j)
  · rw [S.subminor_partD₁, Finset.map_singleton, Function.Embedding.trans_apply, h.2,
      CanonicalMatrixType.matrix_id_eq_one_iff, CanonicalMatrixType.matrix_id_eq_one_iff,
      f.injective.eq_iff]

/-- Restriction of `HasSubmatrixType₁ S .complId e₁` along any chord-index embedding `f`. -/
theorem HasSubmatrixType₁.subminor_complId {α : Type*} {q q' : ℕ} {S : ReducedChordSystem α q}
    {e₁ : Fin q ↪ α} (h : HasSubmatrixType₁ S .complId e₁) (f : Fin q' ↪ Fin q) :
    HasSubmatrixType₁ (S.subminor f) .complId (f.trans e₁) := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [S.subminor_C₁]
    rintro _ ⟨j, rfl⟩
    exact h.mem_C₁ (f j)
  · rw [S.subminor_partD₁, Finset.map_singleton, Function.Embedding.trans_apply, h.2,
      CanonicalMatrixType.matrix_complId_eq_one_iff, CanonicalMatrixType.matrix_complId_eq_one_iff,
      f.injective.ne_iff]

/-- Restriction of `HasSubmatrixType₁ S .lowerTri e₁` along any order embedding `f`. -/
theorem HasSubmatrixType₁.subminor_lowerTri {α : Type*} {q q' : ℕ} {S : ReducedChordSystem α q}
    {e₁ : Fin q ↪ α} (h : HasSubmatrixType₁ S .lowerTri e₁) (f : Fin q' ↪o Fin q) :
    HasSubmatrixType₁ (S.subminor f.toEmbedding) .lowerTri (f.toEmbedding.trans e₁) := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [S.subminor_C₁]
    rintro _ ⟨j, rfl⟩
    exact h.mem_C₁ (f j)
  · rw [S.subminor_partD₁, Finset.map_singleton, Function.Embedding.trans_apply, h.2,
      CanonicalMatrixType.matrix_lowerTri_eq_one_iff,
      CanonicalMatrixType.matrix_lowerTri_eq_one_iff]
    exact f.le_iff_le

/-- Restriction of `HasSubmatrixType₂ S .id e₂` along any chord-index embedding `f`. -/
theorem HasSubmatrixType₂.subminor_id {α : Type*} {q q' : ℕ} {S : ReducedChordSystem α q}
    {e₂ : Fin q ↪ α} (h : HasSubmatrixType₂ S .id e₂) (f : Fin q' ↪ Fin q) :
    HasSubmatrixType₂ (S.subminor f) .id (f.trans e₂) := by
  have hswap := (hasSubmatrixType₁_swapCircuits_iff S .id e₂).mpr h
  simpa [hasSubmatrixType₁_def, hasSubmatrixType₂_def] using hswap.subminor_id f

/-- Restriction of `HasSubmatrixType₂ S .complId e₂` along any chord-index embedding `f`. -/
theorem HasSubmatrixType₂.subminor_complId {α : Type*} {q q' : ℕ} {S : ReducedChordSystem α q}
    {e₂ : Fin q ↪ α} (h : HasSubmatrixType₂ S .complId e₂) (f : Fin q' ↪ Fin q) :
    HasSubmatrixType₂ (S.subminor f) .complId (f.trans e₂) := by
  have hswap := (hasSubmatrixType₁_swapCircuits_iff S .complId e₂).mpr h
  simpa [hasSubmatrixType₁_def, hasSubmatrixType₂_def] using hswap.subminor_complId f

/-- Restriction of `HasSubmatrixType₂ S .lowerTri e₂` along any order embedding `f`. -/
theorem HasSubmatrixType₂.subminor_lowerTri {α : Type*} {q q' : ℕ} {S : ReducedChordSystem α q}
    {e₂ : Fin q ↪ α} (h : HasSubmatrixType₂ S .lowerTri e₂) (f : Fin q' ↪o Fin q) :
    HasSubmatrixType₂ (S.subminor f.toEmbedding) .lowerTri (f.toEmbedding.trans e₂) := by
  have hswap := (hasSubmatrixType₁_swapCircuits_iff S .lowerTri e₂).mpr h
  simpa [hasSubmatrixType₁_def, hasSubmatrixType₂_def] using hswap.subminor_lowerTri f

/-- Two-stage Balogh–Bollobás extraction on a `ReducedChordSystem`: whenever `1 ≤ q` and
`baloghBollobasBeta (baloghBollobasBeta q) ≤ p`, `S` admits a size-`baloghBollobasBeta q` chord
subsystem `S₁ = S.subminor f₁` realizing a canonical matrix `τ₁` on `S₁.C₁` together with a size-`q`
configuration of canonical type `τ₂` inside `S₁`'s second chord matrix on `S₁.C₂`. -/
theorem extract_two_stage_matrices {α : Type*} {p q : ℕ} (S : ReducedChordSystem α p)
    (hq : 1 ≤ q) (hp : baloghBollobasBeta (baloghBollobasBeta q) ≤ p) :
    ∃ (f₁ : Fin (baloghBollobasBeta q) ↪ Fin p)
      (τ₁ : CanonicalMatrixType) (e₁ : Fin (baloghBollobasBeta q) ↪ α)
      (τ₂ : CanonicalMatrixType) (r₂ : Fin q ↪ Fin (baloghBollobasBeta q))
      (e₂ : Fin q ↪ α),
      HasSubmatrixType₁ (S.subminor f₁) τ₁ e₁ ∧
      Set.range e₂ ⊆ (S.subminor f₁).C₂ ∧
      ∀ i j : Fin q,
        e₂ j ∈ (S.subminor f₁).partD₂ {r₂ i} ↔ τ₂.matrix q i j = 1 := by
  classical
  have hfinC₁ : Finite S.C₁ := (S.N.ground_finite.subset S.isCircuit_C₁.subset_ground).to_subtype
  let ft₁ : Fintype S.C₁ := Fintype.ofFinite S.C₁
  let enum₁ : Fin (@Fintype.card S.C₁ ft₁) ≃ S.C₁ := (@Fintype.equivFin S.C₁ ft₁).symm
  have hb1 : 1 ≤ baloghBollobasBeta q := pos_baloghBollobasBeta hq
  obtain ⟨τ₁, hcfg₁⟩ := theorem_balogh_bollobas
    (S.hasZeroOneEntries_chordMatrix₁ enum₁) (S.isSimpleRows_chordMatrix₁ enum₁) hb1 hp
  obtain ⟨f₁, c₁, hsub₁⟩ := Matrix.hasConfig_iff.mp hcfg₁
  let e₁ : Fin (baloghBollobasBeta q) ↪ α :=
    c₁.trans (enum₁.toEmbedding.trans (Function.Embedding.subtype _))
  let S₁ : ReducedChordSystem α (baloghBollobasBeta q) := S.subminor f₁
  have hB₁ : HasSubmatrixType₁ S₁ τ₁ e₁ := by
    refine ⟨?_, fun i j ↦ ?_⟩
    · rw [S.subminor_C₁]
      rintro _ ⟨k, rfl⟩
      exact (enum₁ (c₁ k)).2
    · have hentry : S.chordMatrix₁ enum₁ (f₁ i) (c₁ j) = τ₁.matrix (baloghBollobasBeta q) i j :=
        congrFun (congrFun hsub₁ i) j
      rw [S.subminor_partD₁ f₁ {i}, Finset.map_singleton, ← hentry]
      exact (S.chordMatrix₁_eq_one_iff enum₁ (f₁ i) (c₁ j)).symm
  have hfinC₂ : Finite S₁.C₂ :=
    (S₁.N.ground_finite.subset S₁.isCircuit_C₂.subset_ground).to_subtype
  let ft₂ : Fintype S₁.C₂ := Fintype.ofFinite S₁.C₂
  let enum₂ : Fin (@Fintype.card S₁.C₂ ft₂) ≃ S₁.C₂ := (@Fintype.equivFin S₁.C₂ ft₂).symm
  obtain ⟨τ₂, hcfg₂⟩ := theorem_balogh_bollobas
    (S₁.hasZeroOneEntries_chordMatrix₂ enum₂) (S₁.isSimpleRows_chordMatrix₂ enum₂) hq le_rfl
  obtain ⟨r₂, c₂, hsub₂⟩ := Matrix.hasConfig_iff.mp hcfg₂
  let e₂ : Fin q ↪ α := c₂.trans (enum₂.toEmbedding.trans (Function.Embedding.subtype _))
  refine ⟨f₁, τ₁, e₁, τ₂, r₂, e₂, hB₁, ?_, fun i j ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (enum₂ (c₂ k)).2
  · have hentry : S₁.chordMatrix₂ enum₂ (r₂ i) (c₂ j) = τ₂.matrix q i j :=
      congrFun (congrFun hsub₂ i) j
    rw [← hentry]
    exact (S₁.chordMatrix₂_eq_one_iff enum₂ (r₂ i) (c₂ j)).symm

end ChordMatrices

/-! ### 3. Parity Characterizations and Section 5: Exclusion of Equal Matrix Types -/

section DifferentTypes

private lemma mem_partD₁_iff_odd {α : Type*} {t : ℕ} (S : ReducedChordSystem α t)
    {I : Finset (Fin t)} {e : α} (he : e ∈ S.C₁)
    [DecidablePred fun i ↦ e ∈ S.partD₁ {i}] :
    e ∈ S.partD₁ I ↔ Odd (I.filter fun i ↦ e ∈ S.partD₁ {i}).card := by
  classical
  rw [S.partD₁_def, mem_inter_iff, and_iff_left he, S.cycleD_def,
    Set.mem_finsetSymmDiff_iff_of_decidable]
  have hfilt : (I.filter fun i ↦ e ∈ S.D i) = I.filter fun i ↦ e ∈ S.partD₁ {i} := by
    ext i
    simp only [Finset.mem_filter, S.partD₁_singleton, mem_inter_iff, he, and_true]
  rw [hfilt]

private lemma mem_partD₂_iff_odd {α : Type*} {t : ℕ} (S : ReducedChordSystem α t)
    {I : Finset (Fin t)} {e : α} (he : e ∈ S.C₂)
    [DecidablePred fun i ↦ e ∈ S.partD₂ {i}] :
    e ∈ S.partD₂ I ↔ Odd (I.filter fun i ↦ e ∈ S.partD₂ {i}).card := by
  classical
  rw [S.partD₂_def, mem_inter_iff, and_iff_left he, S.cycleD_def,
    Set.mem_finsetSymmDiff_iff_of_decidable]
  have hfilt : (I.filter fun i ↦ e ∈ S.D i) = I.filter fun i ↦ e ∈ S.partD₂ {i} := by
    ext i
    simp only [Finset.mem_filter, S.partD₂_singleton, mem_inter_iff, he, and_true]
  rw [hfilt]

/-- Under `HasSubmatrixType₁ S τ e₁`, membership of `e₁ j` in `S.partD₁ I` is governed by the
parity of `{i ∈ I | τ.matrix m i j = 1}`. -/
lemma HasSubmatrixType₁.mem_partD₁_iff_odd_matrix {α : Type*} {m : ℕ}
    {S : ReducedChordSystem α m} {τ : CanonicalMatrixType} {e₁ : Fin m ↪ α}
    (h : HasSubmatrixType₁ S τ e₁) (I : Finset (Fin m)) (j : Fin m) :
    e₁ j ∈ S.partD₁ I ↔ Odd (I.filter fun i ↦ τ.matrix m i j = 1).card := by
  classical
  rw [mem_partD₁_iff_odd S (h.mem_C₁ j)]
  exact iff_of_eq <| congrArg (Odd ∘ Finset.card) (Finset.filter_congr fun i _ ↦ h.2 i j)

/-- Under `HasSubmatrixType₂ S τ e₂`, membership of `e₂ j` in `S.partD₂ I` is governed by the
parity of `{i ∈ I | τ.matrix m i j = 1}`. -/
lemma HasSubmatrixType₂.mem_partD₂_iff_odd_matrix {α : Type*} {m : ℕ}
    {S : ReducedChordSystem α m} {τ : CanonicalMatrixType} {e₂ : Fin m ↪ α}
    (h : HasSubmatrixType₂ S τ e₂) (I : Finset (Fin m)) (j : Fin m) :
    e₂ j ∈ S.partD₂ I ↔ Odd (I.filter fun i ↦ τ.matrix m i j = 1).card := by
  have hswap := (hasSubmatrixType₁_swapCircuits_iff S τ e₂).mpr h
  simpa using hswap.mem_partD₁_iff_odd_matrix I j

/-- Under `HasSubmatrixType₁ S .id e₁`, `e₁ j ∈ S.partD₁ I ↔ j ∈ I`. -/
lemma HasSubmatrixType₁.mem_partD₁_iff_of_id {α : Type*} {m : ℕ} {S : ReducedChordSystem α m}
    {e₁ : Fin m ↪ α} (h : HasSubmatrixType₁ S .id e₁) (I : Finset (Fin m)) (j : Fin m) :
    e₁ j ∈ S.partD₁ I ↔ j ∈ I := by
  rw [h.mem_partD₁_iff_odd_matrix]
  have hfilt : (I.filter fun i ↦ CanonicalMatrixType.id.matrix m i j = 1) =
      if j ∈ I then {j} else ∅ := by
    ext i
    simp only [Finset.mem_filter, CanonicalMatrixType.matrix_id_eq_one_iff]
    split_ifs with hj
    · simp only [Finset.mem_singleton]
      exact ⟨fun ⟨_, hij⟩ ↦ hij, fun hij ↦ ⟨hij ▸ hj, hij⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hi hij
      exact hj (hij ▸ hi)
  rw [hfilt]
  split_ifs with hj <;> simp [hj]

/-- Under `HasSubmatrixType₂ S .id e₂`, `e₂ j ∈ S.partD₂ I ↔ j ∈ I`. -/
lemma HasSubmatrixType₂.mem_partD₂_iff_of_id {α : Type*} {m : ℕ} {S : ReducedChordSystem α m}
    {e₂ : Fin m ↪ α} (h : HasSubmatrixType₂ S .id e₂) (I : Finset (Fin m)) (j : Fin m) :
    e₂ j ∈ S.partD₂ I ↔ j ∈ I := by
  have hswap := (hasSubmatrixType₁_swapCircuits_iff S .id e₂).mpr h
  simpa using hswap.mem_partD₁_iff_of_id I j

/-- Under `HasSubmatrixType₁ S .lowerTri e₁`, `e₁ j ∈ S.partD₁ I ↔ Odd (I.filter (j ≤ ·)).card`. -/
lemma HasSubmatrixType₁.mem_partD₁_iff_of_lowerTri {α : Type*} {m : ℕ}
    {S : ReducedChordSystem α m} {e₁ : Fin m ↪ α} (h : HasSubmatrixType₁ S .lowerTri e₁)
    (I : Finset (Fin m)) (j : Fin m) :
    e₁ j ∈ S.partD₁ I ↔ Odd (I.filter (j ≤ ·)).card := by
  rw [h.mem_partD₁_iff_odd_matrix]
  exact iff_of_eq <| congrArg (Odd ∘ Finset.card)
    (Finset.filter_congr fun i _ ↦ CanonicalMatrixType.matrix_lowerTri_eq_one_iff i j)

/-- Under `HasSubmatrixType₂ S .lowerTri e₂`, `e₂ j ∈ S.partD₂ I ↔ Odd (I.filter (j ≤ ·)).card`. -/
lemma HasSubmatrixType₂.mem_partD₂_iff_of_lowerTri {α : Type*} {m : ℕ}
    {S : ReducedChordSystem α m} {e₂ : Fin m ↪ α} (h : HasSubmatrixType₂ S .lowerTri e₂)
    (I : Finset (Fin m)) (j : Fin m) :
    e₂ j ∈ S.partD₂ I ↔ Odd (I.filter (j ≤ ·)).card := by
  have hswap := (hasSubmatrixType₁_swapCircuits_iff S .lowerTri e₂).mpr h
  simpa using hswap.mem_partD₁_iff_of_lowerTri I j

private lemma mem_partD₁_iff_of_complId {α : Type*} {m : ℕ} {S : ReducedChordSystem α m}
    {e₁ : Fin m ↪ α} (h : HasSubmatrixType₁ S .complId e₁) (I : Finset (Fin m)) (j : Fin m) :
    e₁ j ∈ S.partD₁ I ↔ Odd (I.erase j).card := by
  rw [h.mem_partD₁_iff_odd_matrix]
  have hfilt : (I.filter fun i ↦ CanonicalMatrixType.complId.matrix m i j = 1) = I.erase j := by
    ext i
    simp [and_comm]
  rw [hfilt]

private lemma mem_partD₁_of_complId_mem {α : Type*} {m : ℕ} {S : ReducedChordSystem α m}
    {e₁ : Fin m ↪ α} (h : HasSubmatrixType₁ S .complId e₁) {I : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ I) :
    e₁ j ∈ S.partD₁ I ↔ Even I.card := by
  rw [mem_partD₁_iff_of_complId h]
  have hcard : (I.erase j).card + 1 = I.card := Finset.card_erase_add_one hj
  rw [← hcard, Nat.even_add_one, Nat.not_even_iff_odd]

private lemma mem_partD₁_of_complId_notMem {α : Type*} {m : ℕ} {S : ReducedChordSystem α m}
    {e₁ : Fin m ↪ α} (h : HasSubmatrixType₁ S .complId e₁) {I : Finset (Fin m)} {j : Fin m}
    (hj : j ∉ I) :
    e₁ j ∈ S.partD₁ I ↔ Odd I.card := by
  rw [mem_partD₁_iff_of_complId h, Finset.erase_eq_of_notMem hj]

/-- For disjoint nonempty `J₁, J₂ ⊆ Fin q` under `HasSubmatrixType₁ S .id e₁`, each of
`S.partD₁ J₁ ∩ range e₁` and `S.partD₁ J₂ ∩ range e₁` contains an element outside the other. -/
private lemma exists_sdiff_of_hasSubmatrixType₁_id {α : Type*} {q : ℕ}
    {S : ReducedChordSystem α q} {e₁ : Fin q ↪ α} (h : HasSubmatrixType₁ S .id e₁)
    {J₁ J₂ : Finset (Fin q)} (hdj : Disjoint J₁ J₂) (hJ₁ : J₁.Nonempty) (hJ₂ : J₂.Nonempty) :
    ((S.partD₁ J₁ ∩ Set.range e₁) \ (S.partD₁ J₂ ∩ Set.range e₁)).Nonempty ∧
      ((S.partD₁ J₂ ∩ Set.range e₁) \ (S.partD₁ J₁ ∩ Set.range e₁)).Nonempty := by
  obtain ⟨j₁, hj₁⟩ := hJ₁
  obtain ⟨j₂, hj₂⟩ := hJ₂
  have hj₁not : j₁ ∉ J₂ := Finset.disjoint_left.mp hdj hj₁
  have hj₂not : j₂ ∉ J₁ := Finset.disjoint_right.mp hdj hj₂
  refine ⟨⟨e₁ j₁, ⟨(h.mem_partD₁_iff_of_id J₁ j₁).mpr hj₁, mem_range_self j₁⟩,
      fun h2 ↦ hj₁not ((h.mem_partD₁_iff_of_id J₂ j₁).mp h2.1)⟩,
    ⟨e₁ j₂, ⟨(h.mem_partD₁_iff_of_id J₂ j₂).mpr hj₂, mem_range_self j₂⟩,
      fun h1 ↦ hj₂not ((h.mem_partD₁_iff_of_id J₁ j₂).mp h1.1)⟩⟩

/-- For disjoint nonempty `J₁, J₂ ⊆ Fin q` of even union size under
`HasSubmatrixType₁ S .complId e₁`, each of `S.partD₁ J₁ ∩ range e₁` and `S.partD₁ J₂ ∩ range e₁`
contains an element outside the other. -/
private lemma exists_sdiff_of_hasSubmatrixType₁_complId {α : Type*} {q : ℕ}
    {S : ReducedChordSystem α q} {e₁ : Fin q ↪ α} (h : HasSubmatrixType₁ S .complId e₁)
    {J₁ J₂ : Finset (Fin q)} (hdj : Disjoint J₁ J₂) (hJ₁ : J₁.Nonempty) (hJ₂ : J₂.Nonempty)
    (hev : Even (J₁ ∪ J₂).card) :
    ((S.partD₁ J₁ ∩ Set.range e₁) \ (S.partD₁ J₂ ∩ Set.range e₁)).Nonempty ∧
      ((S.partD₁ J₂ ∩ Set.range e₁) \ (S.partD₁ J₁ ∩ Set.range e₁)).Nonempty := by
  obtain ⟨j₁, hj₁⟩ := hJ₁
  obtain ⟨j₂, hj₂⟩ := hJ₂
  have hj₁not : j₁ ∉ J₂ := Finset.disjoint_left.mp hdj hj₁
  have hj₂not : j₂ ∉ J₁ := Finset.disjoint_right.mp hdj hj₂
  rw [Finset.card_union_of_disjoint hdj] at hev
  by_cases hev₁ : Even J₁.card
  · have hev₂ : Even J₂.card := by
      rw [Nat.even_iff] at hev hev₁ ⊢
      omega
    have hnodd₁ : ¬ Odd J₁.card := Nat.not_odd_iff_even.mpr hev₁
    have hnodd₂ : ¬ Odd J₂.card := Nat.not_odd_iff_even.mpr hev₂
    refine ⟨⟨e₁ j₁, ⟨(mem_partD₁_of_complId_mem h hj₁).mpr hev₁, mem_range_self j₁⟩,
        fun h2 ↦ hnodd₂ ((mem_partD₁_of_complId_notMem h hj₁not).mp h2.1)⟩,
      ⟨e₁ j₂, ⟨(mem_partD₁_of_complId_mem h hj₂).mpr hev₂, mem_range_self j₂⟩,
        fun h1 ↦ hnodd₁ ((mem_partD₁_of_complId_notMem h hj₂not).mp h1.1)⟩⟩
  · have hodd₁ : Odd J₁.card := Nat.not_even_iff_odd.mp hev₁
    have hodd₂ : Odd J₂.card := by
      rw [Nat.even_iff] at hev
      rw [Nat.odd_iff] at hodd₁ ⊢
      omega
    have hnev₂ : ¬ Even J₂.card := Nat.not_even_iff_odd.mpr hodd₂
    refine ⟨⟨e₁ j₂, ⟨(mem_partD₁_of_complId_notMem h hj₂not).mpr hodd₁, mem_range_self j₂⟩,
        fun h2 ↦ hnev₂ ((mem_partD₁_of_complId_mem h hj₂).mp h2.1)⟩,
      ⟨e₁ j₁, ⟨(mem_partD₁_of_complId_notMem h hj₁not).mpr hodd₂, mem_range_self j₁⟩,
        fun h1 ↦ hev₁ ((mem_partD₁_of_complId_mem h hj₁).mp h1.1)⟩⟩

private lemma not_strictlyComparable_partD₁_of_id_or_complId {α : Type*} {q : ℕ}
    {S : ReducedChordSystem α q} {τ : CanonicalMatrixType} {e₁ : Fin q ↪ α}
    (hB : HasSubmatrixType₁ S τ e₁) (hτ : τ = .id ∨ τ = .complId)
    {J₁ J₂ : Finset (Fin q)} (hdj : Disjoint J₁ J₂) (hJ₁ : J₁.Nonempty) (hJ₂ : J₂.Nonempty)
    (hev : Even (J₁ ∪ J₂).card) :
    ¬ StrictlyComparable (S.partD₁ J₁) (S.partD₁ J₂) := by
  have hsdiff : ((S.partD₁ J₁ ∩ Set.range e₁) \ (S.partD₁ J₂ ∩ Set.range e₁)).Nonempty ∧
      ((S.partD₁ J₂ ∩ Set.range e₁) \ (S.partD₁ J₁ ∩ Set.range e₁)).Nonempty := by
    rcases hτ with rfl | rfl
    · exact exists_sdiff_of_hasSubmatrixType₁_id hB hdj hJ₁ hJ₂
    · exact exists_sdiff_of_hasSubmatrixType₁_complId hB hdj hJ₁ hJ₂ hev
  intro hsc
  rcases comparable_iff.mp (hsc.inter_comparable (Set.range e₁)) with hsub₁₂ | hsub₂₁
  · obtain ⟨x, hx₁, hx₂⟩ := hsdiff.1
    exact hx₂ (hsub₁₂ hx₁)
  · obtain ⟨x, hx₂, hx₁⟩ := hsdiff.2
    exact hx₁ (hsub₂₁ hx₂)

/-- If `k` is even (`2 ≤ k ≤ q`), no `k`-chord sum forms a circuit with `C₁` in `S₁`, `S₁` realizes
canonical matrix type `τ₁` on `C₁` and contains a `q × q` configuration of canonical type `τ₂` on
`C₂`, and `τ₁ = τ₂`, then both `τ₁` and `τ₂` must equal `.lowerTri`. -/
theorem claim_same_type_imp_lowerTri {α : Type*} {b q k : ℕ}
    (S₁ : ReducedChordSystem α b) {τ₁ τ₂ : CanonicalMatrixType}
    {e₁ : Fin b ↪ α} {r₂ : Fin q ↪ Fin b} {e₂ : Fin q ↪ α}
    (hk_even : Even k) (hk2 : 2 ≤ k) (hkq : k ≤ q)
    (hnc : ∀ J : Finset (Fin b), J.card = k →
      ¬ S₁.N.IsCircuit (symmDiff (S₁.cycleD J) S₁.C₁))
    (hB₁ : HasSubmatrixType₁ S₁ τ₁ e₁)
    (he₂ : Set.range e₂ ⊆ S₁.C₂)
    (hB₂ : ∀ i j : Fin q, e₂ j ∈ S₁.partD₂ {r₂ i} ↔ τ₂.matrix q i j = 1)
    (hsame : τ₁ = τ₂) :
    τ₁ = .lowerTri ∧ τ₂ = .lowerTri := by
  suffices h₁ : τ₁ = .lowerTri from ⟨h₁, hsame.symm.trans h₁⟩
  by_contra hnotT
  have hτ_cases : τ₁ = .id ∨ τ₁ = .complId := by
    cases τ₁ with
    | id => exact Or.inl rfl
    | complId => exact Or.inr rfl
    | lowerTri => exact False.elim (hnotT rfl)
  let S₂ : ReducedChordSystem α q := S₁.subminor r₂
  let e₁' : Fin q ↪ α := r₂.trans e₁
  have hB₁' : HasSubmatrixType₁ S₂ τ₁ e₁' := by
    rcases hτ_cases with rfl | rfl
    · exact hB₁.subminor_id r₂
    · exact hB₁.subminor_complId r₂
  have he₂_S₂ : Set.range e₂ ⊆ S₂.C₂ := (S₁.subminor_C₂ r₂).symm ▸ he₂
  have hB₂' : HasSubmatrixType₂ S₂ τ₁ e₂ := by
    refine ⟨he₂_S₂, fun i j ↦ ?_⟩
    rw [S₁.subminor_partD₂ r₂ {i}, Finset.map_singleton, hsame]
    exact hB₂ i j
  have hkq' : k ≤ (Finset.univ : Finset (Fin q)).card := by simpa using hkq
  obtain ⟨J, _, hJcard⟩ := Finset.exists_subset_card_eq hkq'
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hncJ : ¬ S₂.N.IsCircuit (symmDiff (S₂.cycleD J) S₂.C₁) := by
    rw [S₁.subminor_isCircuit_symmDiff_C₁_iff r₂ J]
    exact hnc (J.map r₂) ((Finset.card_map r₂).trans hJcard)
  obtain ⟨J₁, J₂, hdj, hu, hJ₁ne, hJ₂ne, hsc₁, hdc₂⟩ := lemma_noncircuit_C₁ S₂ hJne hncJ
  let E₁ : Set α := Set.range e₁'
  let E₂ : Set α := Set.range e₂
  have hcompE₁ : Comparable (S₂.partD₁ J₁ ∩ E₁) (S₂.partD₁ J₂ ∩ E₁) := hsc₁.inter_comparable E₁
  have hiff₁₂ : ∀ (I : Finset (Fin q)) (j : Fin q), e₁' j ∈ S₂.partD₁ I ↔ e₂ j ∈ S₂.partD₂ I :=
    fun I j ↦ (hB₁'.mem_partD₁_iff_odd_matrix I j).trans
      (hB₂'.mem_partD₂_iff_odd_matrix I j).symm
  -- Transfer comparability from `E₁` to `E₂` via `B₁' = B₂' = τ₁.matrix q`.
  have hcompE₂ : Comparable (S₂.partD₂ J₁ ∩ E₂) (S₂.partD₂ J₂ ∩ E₂) := by
    rw [comparable_iff]
    rcases comparable_iff.mp hcompE₁ with hsub | hsub
    · left
      rintro _ ⟨heD, j, rfl⟩
      have h1 : e₁' j ∈ S₂.partD₁ J₁ ∩ E₁ := ⟨(hiff₁₂ J₁ j).mpr heD, mem_range_self j⟩
      exact ⟨(hiff₁₂ J₂ j).mp (hsub h1).1, mem_range_self j⟩
    · right
      rintro _ ⟨heD, j, rfl⟩
      have h2 : e₁' j ∈ S₂.partD₁ J₂ ∩ E₁ := ⟨(hiff₁₂ J₂ j).mpr heD, mem_range_self j⟩
      exact ⟨(hiff₁₂ J₁ j).mp (hsub h2).1, mem_range_self j⟩
  have hdcE₂ : DisjointOrCoDisjointOn E₂ (S₂.partD₂ J₁ ∩ E₂) (S₂.partD₂ J₂ ∩ E₂) :=
    hdc₂.inter_mono he₂_S₂
  have hev_union : Even (J₁ ∪ J₂).card := by rwa [hu, hJcard]
  have hB₂_swap : HasSubmatrixType₁ S₂.swapCircuits τ₁ e₂ :=
    (hasSubmatrixType₁_swapCircuits_iff S₂ τ₁ e₂).mpr hB₂'
  have hsdiff₂ : ((S₂.partD₂ J₁ ∩ E₂) \ (S₂.partD₂ J₂ ∩ E₂)).Nonempty ∧
      ((S₂.partD₂ J₂ ∩ E₂) \ (S₂.partD₂ J₁ ∩ E₂)).Nonempty := by
    rcases hτ_cases with rfl | rfl
    · simpa [E₂] using exists_sdiff_of_hasSubmatrixType₁_id hB₂_swap hdj hJ₁ne hJ₂ne
    · simpa [E₂] using exists_sdiff_of_hasSubmatrixType₁_complId hB₂_swap hdj hJ₁ne hJ₂ne hev_union
  have hneE₂_1 : S₂.partD₂ J₁ ∩ E₂ ≠ E₂ := by
    obtain ⟨x, hx₂, hx₁⟩ := hsdiff₂.2
    exact fun heq ↦ hx₁ (heq.symm ▸ hx₂.2)
  have hneE₂_2 : S₂.partD₂ J₂ ∩ E₂ ≠ E₂ := by
    obtain ⟨x, hx₁, hx₂⟩ := hsdiff₂.1
    exact fun heq ↦ hx₂ (heq.symm ▸ hx₁.2)
  rcases Comparable.eq_empty_or_eq_empty_of_disjointOrCoDisjointOn inter_subset_right
      inter_subset_right hcompE₂ hdcE₂ hneE₂_1 hneE₂_2 with hemp₁ | hemp₂
  · obtain ⟨x, hx₁, _⟩ := hsdiff₂.1
    exact notMem_empty x (hemp₁ ▸ hx₁)
  · obtain ⟨x, hx₂, _⟩ := hsdiff₂.2
    exact notMem_empty x (hemp₂ ▸ hx₂)

/-- Auxiliary wrapper equipping `Fin q` with the product partial order
`x ≤ y ↔ x.val ≤ y.val ∧ σ x.val ≤ σ y.val` for Dilworth extraction in Section 5. -/
private structure SigmaPoset {q : ℕ} (_ : Equiv.Perm (Fin q)) where
  val : Fin q
  deriving DecidableEq

private instance instPartialOrderSigmaPoset {q : ℕ} {σ : Equiv.Perm (Fin q)} :
    PartialOrder (SigmaPoset σ) where
  le x y := x.val ≤ y.val ∧ σ x.val ≤ σ y.val
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩
  le_antisymm x y hxy hyx := by
    cases x
    cases y
    exact congrArg SigmaPoset.mk (le_antisymm hxy.1 hyx.1)

private lemma exists_orderEmbedding_comp_perm_fin {q b : ℕ} (r₂ : Fin q ↪ Fin b) :
    ∃ (f : Fin q ↪o Fin b) (σ : Equiv.Perm (Fin q)), ∀ u : Fin q, r₂ (σ u) = f u := by
  let R : Finset (Fin b) := Finset.univ.map r₂
  have hR : R.card = q := by simp [R]
  let iso : Fin q ≃o R := R.orderIsoOfFin hR
  let embR : Fin q ≃ R :=
    { toFun := fun i ↦ ⟨r₂ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun x ↦ (Finset.mem_map.mp x.2).choose
      left_inv := fun i ↦ r₂.injective
        (Finset.mem_map.mp (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
  refine ⟨R.orderEmbOfFin hR, iso.toEquiv.trans embR.symm, fun u ↦ ?_⟩
  have h1 : r₂ (embR.symm (iso u)) = (iso u).1 :=
    congrArg Subtype.val (embR.apply_symm_apply (iso u))
  exact h1.trans (Finset.coe_orderIsoOfFin_apply R hR u)

/-- Erdős–Szekeres dichotomy via Dilworth's chain-partition theorem: for any permutation
`σ : Equiv.Perm (Fin q)` with `(k + 1) ^ 2 ≤ q`, there exists an order embedding
`g : Fin (k + 1) ↪o Fin q` on which `σ ∘ g` is either strictly increasing or strictly
decreasing. -/
private lemma exists_monotone_or_antitone_perm {q k : ℕ} (hq : (k + 1) ^ 2 ≤ q)
    (σ : Equiv.Perm (Fin q)) :
    (∃ g : Fin (k + 1) ↪o Fin q, ∀ ⦃u v : Fin (k + 1)⦄, u < v → σ (g u) < σ (g v)) ∨
      (∃ g : Fin (k + 1) ↪o Fin q, ∀ ⦃u v : Fin (k + 1)⦄, u < v → σ (g v) < σ (g u)) := by
  classical
  let mkEmb : Fin q ↪ SigmaPoset σ := ⟨SigmaPoset.mk, fun a b h ↦ by injection h⟩
  let valEmb : SigmaPoset σ ↪ Fin q :=
    ⟨SigmaPoset.val, fun ⟨a⟩ ⟨b⟩ h ↦ congrArg SigmaPoset.mk h⟩
  let U : Finset (SigmaPoset σ) := Finset.univ.map mkEmb
  have hUcard : U.card = q := by simp [U]
  by_cases hanti : ∃ A : Finset (SigmaPoset σ),
      A ⊆ U ∧ IsAntichain (· ≤ ·) (A : Set (SigmaPoset σ)) ∧ k + 1 ≤ A.card
  · right
    obtain ⟨A, _, hA, hAcard⟩ := hanti
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hAcard
    have hA'anti : IsAntichain (· ≤ ·) (A' : Set (SigmaPoset σ)) :=
      hA.subset (Finset.coe_subset.mpr hA'sub)
    let M : Finset (Fin q) := A'.map valEmb
    have hMcard : M.card = k + 1 := (Finset.card_map valEmb).trans hA'card
    let g : Fin (k + 1) ↪o Fin q := M.orderEmbOfFin hMcard
    refine ⟨g, fun u v huv ↦ ?_⟩
    have huM : g u ∈ M := M.orderEmbOfFin_mem hMcard u
    have hvM : g v ∈ M := M.orderEmbOfFin_mem hMcard v
    obtain ⟨xu, hxuA', hxu_eq⟩ := Finset.mem_map.mp huM
    obtain ⟨xv, hxvA', hxv_eq⟩ := Finset.mem_map.mp hvM
    change xu.val = g u at hxu_eq
    change xv.val = g v at hxv_eq
    have hlt_val : xu.val < xv.val := by
      rw [hxu_eq, hxv_eq]
      exact g.strictMono huv
    have hne_x : xu ≠ xv := fun h ↦ hlt_val.ne (congrArg SigmaPoset.val h)
    have hnle : ¬ (xu ≤ xv) := hA'anti hxuA' hxvA' hne_x
    have hnle_sigma : ¬ (σ xu.val ≤ σ xv.val) := fun hs ↦ hnle ⟨hlt_val.le, hs⟩
    have hlt_sigma : σ xv.val < σ xu.val := not_le.mp hnle_sigma
    rwa [hxu_eq, hxv_eq] at hlt_sigma
  · left
    push Not at hanti
    have hw : ∀ A : Finset (SigmaPoset σ),
        A ⊆ U → IsAntichain (· ≤ ·) (A : Set (SigmaPoset σ)) → A.card ≤ k :=
      fun A hAU hA ↦ Nat.lt_succ_iff.mp (hanti A hAU hA)
    obtain ⟨𝒞, h𝒞card, h𝒞mem, -, h𝒞union⟩ :=
      Finset.exists_chain_partition_of_forall_antichain_le U hw
    have hexC : ∃ C ∈ 𝒞, k + 1 ≤ C.card := by
      by_contra hall
      push Not at hall
      have hle_sum : U.card ≤ ∑ C ∈ 𝒞, C.card := by
        rw [← h𝒞union]
        exact Finset.card_biUnion_le
      have hsum_le : ∑ C ∈ 𝒞, C.card ≤ 𝒞.card * k := by
        calc
          ∑ C ∈ 𝒞, C.card ≤ ∑ _ ∈ 𝒞, k :=
            Finset.sum_le_sum fun C hC ↦ Nat.lt_succ_iff.mp (hall C hC)
          _ = 𝒞.card * k := by simp
      have hkk : U.card ≤ k * k :=
        hle_sum.trans (hsum_le.trans (Nat.mul_le_mul_right k h𝒞card))
      have hsq : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
      omega
    obtain ⟨C, hCmem, hCcard⟩ := hexC
    obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq hCcard
    have hC'chain : IsChain (· ≤ ·) (C' : Set (SigmaPoset σ)) :=
      (h𝒞mem C hCmem).2.2.mono (Finset.coe_subset.mpr hC'sub)
    let M : Finset (Fin q) := C'.map valEmb
    have hMcard : M.card = k + 1 := (Finset.card_map valEmb).trans hC'card
    let g : Fin (k + 1) ↪o Fin q := M.orderEmbOfFin hMcard
    refine ⟨g, fun u v huv ↦ ?_⟩
    have huM : g u ∈ M := M.orderEmbOfFin_mem hMcard u
    have hvM : g v ∈ M := M.orderEmbOfFin_mem hMcard v
    obtain ⟨xu, hxuC', hxu_eq⟩ := Finset.mem_map.mp huM
    obtain ⟨xv, hxvC', hxv_eq⟩ := Finset.mem_map.mp hvM
    change xu.val = g u at hxu_eq
    change xv.val = g v at hxv_eq
    have hlt_val : xu.val < xv.val := by
      rw [hxu_eq, hxv_eq]
      exact g.strictMono huv
    have hne_x : xu ≠ xv := fun h ↦ hlt_val.ne (congrArg SigmaPoset.val h)
    rcases hC'chain hxuC' hxvC' hne_x with hle | hge
    · have hle_sigma : σ xu.val ≤ σ xv.val := hle.2
      have hne_sigma : σ xu.val ≠ σ xv.val := σ.injective.ne hlt_val.ne
      have hlt_sigma : σ xu.val < σ xv.val := lt_of_le_of_ne hle_sigma hne_sigma
      rwa [hxu_eq, hxv_eq] at hlt_sigma
    · exact False.elim (not_le_of_gt hlt_val hge.1)

/-- Parity contradiction for a partition `(I₁, I₂)` of a `k`-element monotone lower-triangular chain
`s : Fin k ↪o Fin b` assuming `s ⟨k - 1, _⟩ ∈ I₁` (covering both the increasing and decreasing
second-circuit chain cases in Section 5). -/
private lemma false_of_lowerTri_chain_partition {α : Type*} {b k : ℕ}
    (S₁ : ReducedChordSystem α b) {e₁ : Fin b ↪ α}
    (hk_even : Even k) (hk2 : 2 ≤ k) (hB₁ : HasSubmatrixType₁ S₁ .lowerTri e₁)
    (s : Fin k ↪o Fin b) (β : Fin k → α) (he₂_β : ∀ j : Fin k, β j ∈ S₁.C₂)
    (topElem : α) (htopC₂ : topElem ∈ S₁.C₂) (htopOut : ∀ j' : Fin k, topElem ∉ S₁.partD₂ {s j'})
    (hβ_cases : (∀ j j' : Fin k, β j ∈ S₁.partD₂ {s j'} ↔ j ≤ j') ∨
      (∀ j j' : Fin k, β j ∈ S₁.partD₂ {s j'} ↔ j' ≤ j))
    {I₁ I₂ : Finset (Fin b)} (hdj : Disjoint I₁ I₂)
    (hu : I₁ ∪ I₂ = Finset.univ.map s.toEmbedding)
    (hI₂ne : I₂.Nonempty)
    (hsc₁ : StrictlyComparable (S₁.partD₁ I₁) (S₁.partD₁ I₂))
    (hdc₂ : DisjointOrCoDisjointOn S₁.C₂ (S₁.partD₂ I₁) (S₁.partD₂ I₂))
    (hkLast : s ⟨k - 1, by omega⟩ ∈ I₁) :
    False := by
  classical
  let kLast : Fin k := ⟨k - 1, by omega⟩
  have hkLast_val : kLast.val = k - 1 := rfl
  let A₁ : Finset (Fin k) := Finset.univ.filter fun j ↦ s j ∈ I₁
  let A₂ : Finset (Fin k) := Finset.univ.filter fun j ↦ s j ∈ I₂
  have hA₁_map : A₁.map s.toEmbedding = I₁ := by
    ext x
    simp only [A₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hxj⟩ ↦ hxj ▸ hj, fun hx ↦ ?_⟩
    have hxS : x ∈ Finset.univ.map s.toEmbedding := hu ▸ Finset.mem_union_left I₂ hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_map.mp hxS
    exact ⟨j, hxj.symm ▸ hx, hxj⟩
  have hA₂_map : A₂.map s.toEmbedding = I₂ := by
    ext x
    simp only [A₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hxj⟩ ↦ hxj ▸ hj, fun hx ↦ ?_⟩
    have hxS : x ∈ Finset.univ.map s.toEmbedding := hu ▸ Finset.mem_union_right I₁ hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_map.mp hxS
    exact ⟨j, hxj.symm ▸ hx, hxj⟩
  have hAdj : Disjoint A₁ A₂ := by
    rw [← Finset.disjoint_map s.toEmbedding, hA₁_map, hA₂_map]
    exact hdj
  have hAu : A₁ ∪ A₂ = Finset.univ := by
    rw [← Finset.map_inj (f := s.toEmbedding), Finset.map_union, hA₁_map, hA₂_map, hu]
  have hA₂ne : A₂.Nonempty := Finset.map_nonempty.mp (hA₂_map.symm ▸ hI₂ne)
  have hkLast_A₁ : kLast ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkLast⟩
  have hkLast_notA₂ : kLast ∉ A₂ := Finset.disjoint_left.mp hAdj hkLast_A₁
  -- Suffix-count parity characterization on `C₁`.
  have hmem₁ : ∀ (A : Finset (Fin k)) (j : Fin k),
      e₁ (s j) ∈ S₁.partD₁ (A.map s.toEmbedding) ↔ Odd (A.filter (j ≤ ·)).card := by
    intro A j
    rw [hB₁.mem_partD₁_iff_of_lowerTri, Finset.filter_map, Finset.card_map]
    exact iff_of_eq <| congrArg (Odd ∘ Finset.card) (Finset.filter_congr fun j' _ ↦ s.le_iff_le)
  have hkLast_in₁ : e₁ (s kLast) ∈ S₁.partD₁ I₁ := by
    rw [← hA₁_map, hmem₁]
    have hfilt : A₁.filter (kLast ≤ ·) = {kLast} := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun h ↦ ⟨h ▸ hkLast_A₁, h ▸ le_rfl⟩⟩
      rw [Fin.le_iff_val_le_val, hkLast_val] at hle
      have := j'.isLt
      exact Fin.ext (by omega)
    rw [hfilt, Finset.card_singleton]
    exact odd_one
  have hkLast_not₂ : e₁ (s kLast) ∉ S₁.partD₁ I₂ := by
    rw [← hA₂_map, hmem₁]
    have hfilt : A₂.filter (kLast ≤ ·) = ∅ := by
      ext j'
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hj'A₂ hle
      rw [Fin.le_iff_val_le_val, hkLast_val] at hle
      have := j'.isLt
      have heq : j' = kLast := Fin.ext (by omega)
      exact hkLast_notA₂ (heq ▸ hj'A₂)
    rw [hfilt]
    simp
  have hsub₁ : S₁.partD₁ I₂ ⊆ S₁.partD₁ I₁ := by
    rcases comparable_iff.mp hsc₁.comparable with h12 | h21
    · exact False.elim (hkLast_not₂ (h12 hkLast_in₁))
    · exact h21
  have himp_a : ∀ j : Fin k, Odd (A₂.filter (j ≤ ·)).card → Odd (A₁.filter (j ≤ ·)).card := by
    intro j hodd₂
    rw [← hmem₁, hA₁_map]
    exact hsub₁ ((hA₂_map ▸ (hmem₁ A₂ j).mpr hodd₂))
  -- `topElem` lies outside `partD₂ I₁ ∪ partD₂ I₂`, forcing `Disjoint (partD₂ I₁) (partD₂ I₂)`.
  have htop_not : ∀ A : Finset (Fin k), topElem ∉ S₁.partD₂ (A.map s.toEmbedding) := by
    intro A
    rw [mem_partD₂_iff_odd S₁ htopC₂, Finset.filter_map, Finset.card_map]
    have hemp : A.filter ((fun i ↦ topElem ∈ S₁.partD₂ {i}) ∘ ⇑s.toEmbedding) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j' _ ↦ htopOut j'
    rw [hemp]
    simp
  have hdj₂ : Disjoint (S₁.partD₂ I₁) (S₁.partD₂ I₂) := by
    rcases disjointOrCoDisjointOn_iff.mp hdc₂ with hdj₂ | hcodj₂
    · exact hdj₂
    · exfalso
      rw [coDisjointOn_iff] at hcodj₂
      exact hcodj₂.le_bot ⟨⟨htopC₂, hA₁_map ▸ htop_not A₁⟩, ⟨htopC₂, hA₂_map ▸ htop_not A₂⟩⟩
  -- Finish both chain directions.
  rcases hβ_cases with hinc | hdec
  · have hmem₂_inc : ∀ (A : Finset (Fin k)) (j : Fin k),
        β j ∈ S₁.partD₂ (A.map s.toEmbedding) ↔ Odd (A.filter (j ≤ ·)).card := by
      intro A j
      rw [mem_partD₂_iff_odd S₁ (he₂_β j), Finset.filter_map, Finset.card_map]
      exact iff_of_eq <| congrArg (Odd ∘ Finset.card) (Finset.filter_congr fun j' _ ↦ hinc j j')
    let j₀ : Fin k := A₂.max' hA₂ne
    have hj₀_A₂ : j₀ ∈ A₂ := Finset.max'_mem A₂ hA₂ne
    have hfilt₀ : A₂.filter (j₀ ≤ ·) = {j₀} := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hj'A₂, hle⟩ ↦ le_antisymm (Finset.le_max' A₂ j' hj'A₂) hle,
        fun h ↦ ⟨h ▸ hj₀_A₂, h ▸ le_rfl⟩⟩
    have hodd₂ : Odd (A₂.filter (j₀ ≤ ·)).card := by
      rw [hfilt₀, Finset.card_singleton]; exact odd_one
    have hodd₁ : Odd (A₁.filter (j₀ ≤ ·)).card := himp_a j₀ hodd₂
    exact hdj₂.le_bot ⟨hA₁_map ▸ (hmem₂_inc A₁ j₀).mpr hodd₁,
      hA₂_map ▸ (hmem₂_inc A₂ j₀).mpr hodd₂⟩
  · have hmem₂_dec : ∀ (A : Finset (Fin k)) (j : Fin k),
        β j ∈ S₁.partD₂ (A.map s.toEmbedding) ↔ Odd (A.filter (· ≤ j)).card := by
      intro A j
      rw [mem_partD₂_iff_odd S₁ (he₂_β j), Finset.filter_map, Finset.card_map]
      exact iff_of_eq <| congrArg (Odd ∘ Finset.card) (Finset.filter_congr fun j' _ ↦ hdec j j')
    have hnot_both_b : ∀ j : Fin k,
        ¬ (Odd (A₁.filter (· ≤ j)).card ∧ Odd (A₂.filter (· ≤ j)).card) := fun j ⟨h1, h2⟩ ↦
      hdj₂.le_bot ⟨hA₁_map ▸ (hmem₂_dec A₁ j).mpr h1, hA₂_map ▸ (hmem₂_dec A₂ j).mpr h2⟩
    have hcard_sum : A₁.card + A₂.card = k := by
      rw [← Finset.card_union_of_disjoint hAdj, hAu, Finset.card_univ, Fintype.card_fin]
    have hfilt_last : ∀ A : Finset (Fin k), A.filter (· ≤ kLast) = A := fun A ↦
      Finset.filter_true_of_mem fun j' _ ↦ by
        rw [Fin.le_iff_val_le_val, hkLast_val]
        have := j'.isLt
        omega
    have hevA₁ : Even A₁.card := by
      by_contra hn
      have hodd₁ : Odd A₁.card := Nat.not_even_iff_odd.mp hn
      have hodd₂ : Odd A₂.card := by
        rw [Nat.even_iff] at hk_even
        rw [Nat.odd_iff] at hodd₁ ⊢
        omega
      exact hnot_both_b kLast ⟨(hfilt_last A₁).symm ▸ hodd₁, (hfilt_last A₂).symm ▸ hodd₂⟩
    have hevA₂ : Even A₂.card := by
      rw [Nat.even_iff] at hk_even hevA₁ ⊢
      omega
    let m₀ : Fin k := A₂.min' hA₂ne
    have hm₀_A₂ : m₀ ∈ A₂ := Finset.min'_mem A₂ hA₂ne
    have hm₀_ne_last : m₀ ≠ kLast := fun heq ↦ hkLast_notA₂ (heq ▸ hm₀_A₂)
    have hm₀_lt : m₀.val + 1 < k := by
      have h1 : m₀.val < k := m₀.isLt
      have h2 : m₀.val ≠ k - 1 := fun h ↦ hm₀_ne_last (Fin.ext h)
      omega
    have hfiltA₁_m₀ : A₁.filter (· ≤ m₀) = Finset.Iio m₀ := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_Iio]
      constructor
      · rintro ⟨hj'A₁, hle⟩
        exact lt_of_le_of_ne hle fun heq ↦ Finset.disjoint_left.mp hAdj hj'A₁ (heq ▸ hm₀_A₂)
      · intro hlt
        have hnotA₂ : j' ∉ A₂ := fun hj'A₂ ↦ not_lt_of_ge (Finset.min'_le A₂ j' hj'A₂) hlt
        have hj'U : j' ∈ A₁ ∪ A₂ := hAu.symm ▸ Finset.mem_univ j'
        exact ⟨(Finset.mem_union.mp hj'U).resolve_right hnotA₂, hlt.le⟩
    have hfiltA₂_m₀ : A₂.filter (· ≤ m₀) = {m₀} := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hj'A₂, hle⟩ ↦ le_antisymm hle (Finset.min'_le A₂ j' hj'A₂),
        fun h ↦ ⟨h ▸ hm₀_A₂, h ▸ le_rfl⟩⟩
    have hb₁_m₀ : (A₁.filter (· ≤ m₀)).card = m₀.val := by
      rw [hfiltA₁_m₀, Fin.card_Iio]
    have hb₂_m₀ : (A₂.filter (· ≤ m₀)).card = 1 := by
      rw [hfiltA₂_m₀, Finset.card_singleton]
    have hev_m₀ : Even m₀.val := by
      by_contra hn
      exact hnot_both_b m₀ ⟨hb₁_m₀.symm ▸ Nat.not_even_iff_odd.mp hn, hb₂_m₀.symm ▸ odd_one⟩
    let m₁ : Fin k := ⟨m₀.val + 1, hm₀_lt⟩
    have hm₁_val : m₁.val = m₀.val + 1 := rfl
    have hsplit : ∀ A : Finset (Fin k),
        (A.filter (· ≤ m₀)).card + (A.filter (m₁ ≤ ·)).card = A.card := by
      intro A
      have hdjA : Disjoint (A.filter (· ≤ m₀)) (A.filter (m₁ ≤ ·)) :=
        Finset.disjoint_left.mpr fun j' h1 h2 ↦ by
          have hle1 := (Finset.mem_filter.mp h1).2
          have hle2 := (Finset.mem_filter.mp h2).2
          rw [Fin.le_iff_val_le_val] at hle1
          rw [Fin.le_iff_val_le_val, hm₁_val] at hle2
          omega
      have huA : A.filter (· ≤ m₀) ∪ A.filter (m₁ ≤ ·) = A := by
        ext j'
        simp only [Finset.mem_union, Finset.mem_filter, Fin.le_iff_val_le_val, hm₁_val]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hj' ↦ if hle : j'.val ≤ m₀.val then Or.inl ⟨hj', hle⟩
            else Or.inr ⟨hj', by omega⟩⟩
      rw [← Finset.card_union_of_disjoint hdjA, huA]
    have hsplit₁ := hsplit A₁
    have hsplit₂ := hsplit A₂
    rw [hb₁_m₀] at hsplit₁
    rw [hb₂_m₀] at hsplit₂
    have hodd_a₂ : Odd (A₂.filter (m₁ ≤ ·)).card := by
      rw [Nat.even_iff] at hevA₂
      rw [Nat.odd_iff]
      omega
    have hnodd_a₁ : ¬ Odd (A₁.filter (m₁ ≤ ·)).card := by
      rw [Nat.even_iff] at hevA₁ hev_m₀
      rw [Nat.odd_iff]
      omega
    exact hnodd_a₁ (himp_a m₁ hodd_a₂)

/-- Main theorem of Section 5: if `k` is even (`2 ≤ k`), `(k + 1) ^ 2 ≤ q`, and no `k`-chord sum
forms a circuit with `C₁` in `S₁`, then the canonical matrix types `τ₁` on `C₁` and `τ₂` on `C₂`
are distinct (`τ₁ ≠ τ₂`). -/
theorem claim_different_types {α : Type*} {b q k : ℕ}
    (S₁ : ReducedChordSystem α b) {τ₁ τ₂ : CanonicalMatrixType}
    {e₁ : Fin b ↪ α} {r₂ : Fin q ↪ Fin b} {e₂ : Fin q ↪ α}
    (hk_even : Even k) (hk2 : 2 ≤ k) (hq : (k + 1) ^ 2 ≤ q)
    (hnc : ∀ J : Finset (Fin b), J.card = k →
      ¬ S₁.N.IsCircuit (symmDiff (S₁.cycleD J) S₁.C₁))
    (hB₁ : HasSubmatrixType₁ S₁ τ₁ e₁)
    (he₂ : Set.range e₂ ⊆ S₁.C₂)
    (hB₂ : ∀ i j : Fin q, e₂ j ∈ S₁.partD₂ {r₂ i} ↔ τ₂.matrix q i j = 1) :
    τ₁ ≠ τ₂ := by
  intro hsame
  have hkq : k ≤ q := by
    have hsq : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
    omega
  obtain ⟨rfl, rfl⟩ :=
    claim_same_type_imp_lowerTri S₁ hk_even hk2 hkq hnc hB₁ he₂ hB₂ hsame
  obtain ⟨f, σ, hr₂σ⟩ := exists_orderEmbedding_comp_perm_fin r₂
  have hF₂ : ∀ u v : Fin q, e₂ v ∈ S₁.partD₂ {f u} ↔ v ≤ σ u := by
    intro u v
    rw [← hr₂σ u, hB₂ (σ u) v, CanonicalMatrixType.matrix_lowerTri_eq_one_iff]
  have hex_chain :
      ∃ (s : Fin k ↪o Fin b) (β : Fin k → α) (topElem : α),
        (∀ j : Fin k, β j ∈ S₁.C₂) ∧ topElem ∈ S₁.C₂ ∧
        (∀ j' : Fin k, topElem ∉ S₁.partD₂ {s j'}) ∧
        ((∀ j j' : Fin k, β j ∈ S₁.partD₂ {s j'} ↔ j ≤ j') ∨
          (∀ j j' : Fin k, β j ∈ S₁.partD₂ {s j'} ↔ j' ≤ j)) := by
    rcases exists_monotone_or_antitone_perm hq σ with ⟨g, hg_inc⟩ | ⟨g, hg_dec⟩
    · let s : Fin k ↪o Fin b := OrderEmbedding.ofStrictMono (fun j ↦ f (g j.castSucc))
        (fun i j hij ↦ f.strictMono (g.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)))
      let σg : Fin (k + 1) ↪o Fin q := OrderEmbedding.ofStrictMono (fun u ↦ σ (g u))
        (fun u v huv ↦ hg_inc huv)
      refine ⟨s, fun j ↦ e₂ (σg j.castSucc), e₂ (σg (Fin.last k)),
        fun j ↦ he₂ (mem_range_self _), he₂ (mem_range_self _), fun j' ↦ ?_, Or.inl fun j j' ↦ ?_⟩
      · change ¬ e₂ (σg (Fin.last k)) ∈ S₁.partD₂ {f (g j'.castSucc)}
        rw [hF₂]
        change ¬ σg (Fin.last k) ≤ σg j'.castSucc
        rw [σg.le_iff_le]
        exact not_le_of_gt (Fin.castSucc_lt_last j')
      · change e₂ (σg j.castSucc) ∈ S₁.partD₂ {f (g j'.castSucc)} ↔ j ≤ j'
        rw [hF₂]
        change σg j.castSucc ≤ σg j'.castSucc ↔ j ≤ j'
        rw [σg.le_iff_le, Fin.castSucc_le_castSucc_iff]
    · let s : Fin k ↪o Fin b := OrderEmbedding.ofStrictMono (fun j ↦ f (g j.succ))
        (fun i j hij ↦ f.strictMono (g.strictMono (Fin.succ_lt_succ_iff.mpr hij)))
      have h_anti_le : ∀ u v : Fin (k + 1), σ (g u) ≤ σ (g v) ↔ v ≤ u := by
        intro u v
        rcases lt_trichotomy v u with hvu | rfl | huv
        · exact iff_of_true (hg_dec hvu).le hvu.le
        · exact iff_of_true le_rfl le_rfl
        · exact iff_of_false (not_le_of_gt (hg_dec huv)) (not_le_of_gt huv)
      refine ⟨s, fun j ↦ e₂ (σ (g j.succ)), e₂ (σ (g 0)),
        fun j ↦ he₂ (mem_range_self _), he₂ (mem_range_self _), fun j' ↦ ?_, Or.inr fun j j' ↦ ?_⟩
      · change ¬ e₂ (σ (g 0)) ∈ S₁.partD₂ {f (g j'.succ)}
        rw [hF₂, h_anti_le]
        exact not_le_of_gt (Fin.succ_pos j')
      · change e₂ (σ (g j.succ)) ∈ S₁.partD₂ {f (g j'.succ)} ↔ j' ≤ j
        rw [hF₂, h_anti_le, Fin.succ_le_succ_iff]
  obtain ⟨s, β, topElem, he₂_β, htopC₂, htopOut, hβ_cases⟩ := hex_chain
  let S_set : Finset (Fin b) := Finset.univ.map s.toEmbedding
  have hScard : S_set.card = k := by simp [S_set]
  have hSne : S_set.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨I₁, I₂, hdj, hu, hI₁ne, hI₂ne, hsc₁, hdc₂⟩ :=
    lemma_noncircuit_C₁ S₁ hSne (hnc S_set hScard)
  let kLast : Fin k := ⟨k - 1, by omega⟩
  have hkLast_mem : s kLast ∈ I₁ ∪ I₂ :=
    hu.symm ▸ Finset.mem_map.mpr ⟨kLast, Finset.mem_univ kLast, rfl⟩
  rcases Finset.mem_union.mp hkLast_mem with hin₁ | hin₂
  · exact false_of_lowerTri_chain_partition S₁ hk_even hk2 hB₁ s β he₂_β topElem htopC₂ htopOut
      hβ_cases hdj hu hI₂ne hsc₁ hdc₂ hin₁
  · exact false_of_lowerTri_chain_partition S₁ hk_even hk2 hB₁ s β he₂_β topElem htopC₂ htopOut
      hβ_cases hdj.symm (Finset.union_comm I₂ I₁ ▸ hu) hI₁ne hsc₁.symm hdc₂.symm hin₂

end DifferentTypes

/-! ### 4. Section 6.0–6.1: Simultaneous Alignment and Reduction to `(T_q, I_q)` -/

section AlignmentAndObservations

/-- Simultaneous row and column alignment for distinct canonical matrix types: whenever `τ₁ ≠ τ₂`,
`S₁` admits a size-`q` chord subsystem `S₂ = S₁.subminor ρ` simultaneously satisfying
`HasSubmatrixType₁ S₂ τ₁ e₁'` and `HasSubmatrixType₂ S₂ τ₂ e₂'`. -/
theorem align_different_types {α : Type*} {b q : ℕ} (S₁ : ReducedChordSystem α b)
    {τ₁ τ₂ : CanonicalMatrixType} {e₁ : Fin b ↪ α} {r₂ : Fin q ↪ Fin b} {e₂ : Fin q ↪ α}
    (hB₁ : HasSubmatrixType₁ S₁ τ₁ e₁) (he₂ : Set.range e₂ ⊆ S₁.C₂)
    (hB₂ : ∀ i j : Fin q, e₂ j ∈ S₁.partD₂ {r₂ i} ↔ τ₂.matrix q i j = 1)
    (hne : τ₁ ≠ τ₂) :
    ∃ (ρ : Fin q ↪ Fin b) (e₁' e₂' : Fin q ↪ α),
      HasSubmatrixType₁ (S₁.subminor ρ) τ₁ e₁' ∧
      HasSubmatrixType₂ (S₁.subminor ρ) τ₂ e₂' := by
  cases τ₁ with
  | id =>
    refine ⟨r₂, r₂.trans e₁, e₂, hB₁.subminor_id r₂, (S₁.subminor_C₂ r₂).symm ▸ he₂, fun i j ↦ ?_⟩
    rw [S₁.subminor_partD₂ r₂ {i}, Finset.map_singleton]
    exact hB₂ i j
  | complId =>
    refine ⟨r₂, r₂.trans e₁, e₂, hB₁.subminor_complId r₂, (S₁.subminor_C₂ r₂).symm ▸ he₂,
      fun i j ↦ ?_⟩
    rw [S₁.subminor_partD₂ r₂ {i}, Finset.map_singleton]
    exact hB₂ i j
  | lowerTri =>
    obtain ⟨f, σ, hr₂σ⟩ := exists_orderEmbedding_comp_perm_fin r₂
    refine ⟨f.toEmbedding, f.toEmbedding.trans e₁, σ.toEmbedding.trans e₂,
      hB₁.subminor_lowerTri f, ?_, fun i j ↦ ?_⟩
    · rw [S₁.subminor_C₂]
      rintro _ ⟨u, rfl⟩
      exact he₂ (mem_range_self (σ u))
    · rw [S₁.subminor_partD₂ f.toEmbedding {i}, Finset.map_singleton]
      change e₂ (σ j) ∈ S₁.partD₂ {f i} ↔ τ₂.matrix q i j = 1
      rw [← hr₂σ i, hB₂ (σ i) (σ j)]
      cases τ₂ with
      | id =>
        rw [CanonicalMatrixType.matrix_id_eq_one_iff, CanonicalMatrixType.matrix_id_eq_one_iff,
          σ.injective.eq_iff]
      | complId =>
        rw [CanonicalMatrixType.matrix_complId_eq_one_iff,
          CanonicalMatrixType.matrix_complId_eq_one_iff, σ.injective.ne_iff]
      | lowerTri => exact False.elim (hne rfl)

/-- If `k` is even (`2 ≤ k ≤ q`), no `k`-chord sum forms a circuit with `C₁` in `S₂`, `S₂` has
canonical submatrix type `τ₁` on `C₁`, and `τ₁ ≠ τ₂`, then `τ₁ = .lowerTri` and
`τ₂ ∈ {.id, .complId}`. -/
theorem obs_B₁_lowerTri_B₂_id_or_complId {α : Type*} {q k : ℕ}
    (S₂ : ReducedChordSystem α q) {τ₁ τ₂ : CanonicalMatrixType} {e₁' : Fin q ↪ α}
    (hk_even : Even k) (hk2 : 2 ≤ k) (hkq : k ≤ q)
    (hnc : ∀ I : Finset (Fin q), I.card = k →
      ¬ S₂.N.IsCircuit (symmDiff (S₂.cycleD I) S₂.C₁))
    (hB₁ : HasSubmatrixType₁ S₂ τ₁ e₁') (hne : τ₁ ≠ τ₂) :
    τ₁ = .lowerTri ∧ (τ₂ = .id ∨ τ₂ = .complId) := by
  have hτ₁ : τ₁ = .lowerTri := by
    by_contra hnotT
    have hτ_cases : τ₁ = .id ∨ τ₁ = .complId := by
      cases τ₁ with
      | id => exact Or.inl rfl
      | complId => exact Or.inr rfl
      | lowerTri => exact False.elim (hnotT rfl)
    have hkq' : k ≤ (Finset.univ : Finset (Fin q)).card := by simpa using hkq
    obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq hkq'
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨I₁, I₂, hdj, hu, hI₁ne, hI₂ne, hsc₁, -⟩ :=
      lemma_noncircuit_C₁ S₂ hIne (hnc I hIcard)
    have hev_u : Even (I₁ ∪ I₂).card := by rwa [hu, hIcard]
    exact not_strictlyComparable_partD₁_of_id_or_complId hB₁ hτ_cases hdj hI₁ne hI₂ne hev_u hsc₁
  refine ⟨hτ₁, ?_⟩
  cases τ₂ with
  | id => exact Or.inl rfl
  | complId => exact Or.inr rfl
  | lowerTri => exact False.elim (hne hτ₁)

/-- When `HasSubmatrixType₂ S₂ .id e₂'` holds, `symmDiff (S₂.cycleD V) S₂.C₂` is a circuit of `S₂.N`
for every nonempty `V ⊆ Fin q`. -/
theorem isCircuit_symmDiff_C₂_of_hasSubmatrixType₂_id {α : Type*} {q : ℕ}
    (S₂ : ReducedChordSystem α q) {e₂' : Fin q ↪ α} (hB₂ : HasSubmatrixType₂ S₂ .id e₂')
    {V : Finset (Fin q)} (hV : V.Nonempty) :
    S₂.N.IsCircuit (symmDiff (S₂.cycleD V) S₂.C₂) := by
  by_contra hnc
  obtain ⟨V₁, V₂, hdj, _, hV₁ne, hV₂ne, hsc₂, -⟩ := lemma_noncircuit_C₂ S₂ hV hnc
  have hB₂_swap : HasSubmatrixType₁ S₂.swapCircuits .id e₂' :=
    (hasSubmatrixType₁_swapCircuits_iff S₂ .id e₂').mpr hB₂
  have hsdiff : ((S₂.partD₂ V₁ ∩ Set.range e₂') \ (S₂.partD₂ V₂ ∩ Set.range e₂')).Nonempty ∧
      ((S₂.partD₂ V₂ ∩ Set.range e₂') \ (S₂.partD₂ V₁ ∩ Set.range e₂')).Nonempty := by
    simpa using exists_sdiff_of_hasSubmatrixType₁_id hB₂_swap hdj hV₁ne hV₂ne
  rcases comparable_iff.mp (hsc₂.inter_comparable (Set.range e₂')) with hsub₁₂ | hsub₂₁
  · obtain ⟨x, hx₁, hx₂⟩ := hsdiff.1
    exact hx₂ (hsub₁₂ hx₁)
  · obtain ⟨y, hy₂, hy₁⟩ := hsdiff.2
    exact hy₁ (hsub₂₁ hy₂)

/-- When `HasSubmatrixType₂ S₂ .id e₂'` holds, `symmDiff (symmDiff (S₂.cycleD V) S₂.C₁) S₂.C₂` is a
circuit of `S₂.N` for every nonempty `V ⊆ Fin q`. -/
theorem isCircuit_symmDiff_C₁_C₂_of_hasSubmatrixType₂_id {α : Type*} {q : ℕ}
    (S₂ : ReducedChordSystem α q) {e₂' : Fin q ↪ α} (hB₂ : HasSubmatrixType₂ S₂ .id e₂')
    {V : Finset (Fin q)} (hV : V.Nonempty) :
    S₂.N.IsCircuit (symmDiff (symmDiff (S₂.cycleD V) S₂.C₁) S₂.C₂) := by
  by_contra hnc
  obtain ⟨V₁, V₂, hdj, _, hV₁ne, hV₂ne, -, hsc₂⟩ := lemma_noncircuit_C₁_C₂ S₂ hV hnc
  have hB₂_swap : HasSubmatrixType₁ S₂.swapCircuits .id e₂' :=
    (hasSubmatrixType₁_swapCircuits_iff S₂ .id e₂').mpr hB₂
  have hsdiff : ((S₂.partD₂ V₁ ∩ Set.range e₂') \ (S₂.partD₂ V₂ ∩ Set.range e₂')).Nonempty ∧
      ((S₂.partD₂ V₂ ∩ Set.range e₂') \ (S₂.partD₂ V₁ ∩ Set.range e₂')).Nonempty := by
    simpa using exists_sdiff_of_hasSubmatrixType₁_id hB₂_swap hdj hV₁ne hV₂ne
  rcases comparable_iff.mp (hsc₂.inter_comparable (Set.range e₂')) with hsub₁₂ | hsub₂₁
  · obtain ⟨x, hx₁, hx₂⟩ := hsdiff.1
    exact hx₂ (hsub₁₂ hx₁)
  · obtain ⟨y, hy₂, hy₁⟩ := hsdiff.2
    exact hy₁ (hsub₂₁ hy₂)

/-- If `k` is even (`2 ≤ k`) and `HasSubmatrixType₂ S₂ τ₂ e₂'` holds with `τ₂ ∈ {.id, .complId}`,
then for every `k`-element subset `I ⊆ Fin q`, both `symmDiff (S₂.cycleD I) S₂.C₂` and
`symmDiff (symmDiff (S₂.cycleD I) S₂.C₁) S₂.C₂` are circuits of `S₂.N`. -/
theorem obs_D_C₂_and_D_C₁_C₂_circuits {α : Type*} {q k : ℕ}
    (S₂ : ReducedChordSystem α q) {τ₂ : CanonicalMatrixType} {e₂' : Fin q ↪ α}
    (hk_even : Even k) (hk2 : 2 ≤ k)
    (hB₂ : HasSubmatrixType₂ S₂ τ₂ e₂') (hτ₂ : τ₂ = .id ∨ τ₂ = .complId)
    {I : Finset (Fin q)} (hIcard : I.card = k) :
    S₂.N.IsCircuit (symmDiff (S₂.cycleD I) S₂.C₂) ∧
      S₂.N.IsCircuit (symmDiff (symmDiff (S₂.cycleD I) S₂.C₁) S₂.C₂) := by
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hB₂_swap : HasSubmatrixType₁ S₂.swapCircuits τ₂ e₂' :=
    (hasSubmatrixType₁_swapCircuits_iff S₂ τ₂ e₂').mpr hB₂
  refine ⟨?_, ?_⟩
  · by_contra hnc
    obtain ⟨I₁, I₂, hdj, hu, hI₁ne, hI₂ne, hsc₂, -⟩ := lemma_noncircuit_C₂ S₂ hIne hnc
    have hev_u : Even (I₁ ∪ I₂).card := by rwa [hu, hIcard]
    have hsc_swap : StrictlyComparable (S₂.swapCircuits.partD₁ I₁) (S₂.swapCircuits.partD₁ I₂) :=
      by simpa using hsc₂
    exact not_strictlyComparable_partD₁_of_id_or_complId hB₂_swap hτ₂ hdj hI₁ne hI₂ne hev_u
      hsc_swap
  · by_contra hnc
    obtain ⟨I₁, I₂, hdj, hu, hI₁ne, hI₂ne, -, hsc₂⟩ := lemma_noncircuit_C₁_C₂ S₂ hIne hnc
    have hev_u : Even (I₁ ∪ I₂).card := by rwa [hu, hIcard]
    have hsc_swap : StrictlyComparable (S₂.swapCircuits.partD₁ I₁) (S₂.swapCircuits.partD₁ I₂) :=
      by simpa using hsc₂
    exact not_strictlyComparable_partD₁_of_id_or_complId hB₂_swap hτ₂ hdj hI₁ne hI₂ne hev_u
      hsc_swap

/-- Chord-flipping normalization from `τ₂ ∈ {.id, .complId}` to `.id`: when `k` is even, replacing
every chord `D i` by `symmDiff (D i) C₂` whenever `τ₂ = .complId` preserves the matroid `N`, `C₁`,
`C₂`, non-circuit `k`-sums for `C₁`, and `HasSubmatrixType₁ ... .lowerTri e₁'` while turning
`HasSubmatrixType₂ ... τ₂ e₂'` into `HasSubmatrixType₂ ... .id e₂'`. -/
theorem obs_reduce_to_lowerTri_and_id {α : Type*} {q k : ℕ}
    (S₂ : ReducedChordSystem α q) {τ₂ : CanonicalMatrixType} {e₁' e₂' : Fin q ↪ α}
    (hk_even : Even k)
    (hnc : ∀ J : Finset (Fin q), J.card = k →
      ¬ S₂.N.IsCircuit (symmDiff (S₂.cycleD J) S₂.C₁))
    (hB₁ : HasSubmatrixType₁ S₂ .lowerTri e₁')
    (hB₂ : HasSubmatrixType₂ S₂ τ₂ e₂') (hτ₂ : τ₂ = .id ∨ τ₂ = .complId) :
    ∃ S' : ReducedChordSystem α q,
      S'.N = S₂.N ∧ S'.C₁ = S₂.C₁ ∧ S'.C₂ = S₂.C₂ ∧ S'.x = S₂.x ∧
      (∀ J : Finset (Fin q), J.card = k →
        ¬ S'.N.IsCircuit (symmDiff (S'.cycleD J) S'.C₁)) ∧
      HasSubmatrixType₁ S' .lowerTri e₁' ∧
      HasSubmatrixType₂ S' .id e₂' := by
  rcases hτ₂ with rfl | rfl
  · exact ⟨S₂, rfl, rfl, rfl, rfl, hnc, hB₁, hB₂⟩
  · refine ⟨S₂.flipChordsC₂, S₂.flipChordsC₂_N, S₂.flipChordsC₂_C₁, S₂.flipChordsC₂_C₂,
      S₂.flipChordsC₂_x, fun J hJcard ↦ ?_, ?_, ?_⟩
    · have hevJ : Even J.card := hJcard ▸ hk_even
      simp only [S₂.flipChordsC₂_N, S₂.flipChordsC₂_C₁, S₂.flipChordsC₂_cycleD, hevJ, ↓reduceIte]
      exact hnc J hJcard
    · refine ⟨S₂.flipChordsC₂_C₁.symm ▸ hB₁.1, fun i j ↦ ?_⟩
      rw [S₂.flipChordsC₂_partD₁]
      exact hB₁.2 i j
    · refine ⟨S₂.flipChordsC₂_C₂.symm ▸ hB₂.1, fun i j ↦ ?_⟩
      rw [S₂.flipChordsC₂_partD₂_singleton, mem_sdiff, and_iff_right (hB₂.mem_C₂ j), hB₂.2 i j,
        CanonicalMatrixType.matrix_complId_eq_one_iff, not_not,
        CanonicalMatrixType.matrix_id_eq_one_iff]

/-- Master matrix-reduction theorem combining two-stage Balogh–Bollobás extraction, Section 5
different-type forcing, row/column alignment, and `C₂`-chord flipping: whenever `k` is even,
`2 ≤ k`, `(k + 1) ^ 2 ≤ q`, `baloghBollobasBeta (baloghBollobasBeta q) ≤ p`, and no `k`-chord sum
forms a circuit with `C₁` in `S`, there exists a size-`q` reduced chord system `S'` preserving
`C₁`, `C₂`, lifting `ScenarioS2` back to `S`, keeping all `k`-chord sums non-circuits with `C₁`,
and realizing `(T_q, I_q)` via `HasSubmatrixType₁ S' .lowerTri e₁'` and
`HasSubmatrixType₂ S' .id e₂'`. -/
theorem exists_lowerTri_id_subsystem {α : Type*} {p q k : ℕ}
    (S : ReducedChordSystem α p)
    (hk_even : Even k) (hk2 : 2 ≤ k) (hq : (k + 1) ^ 2 ≤ q)
    (hp : baloghBollobasBeta (baloghBollobasBeta q) ≤ p)
    (hnc : ∀ J : Finset (Fin p), J.card = k →
      ¬ S.N.IsCircuit (symmDiff (S.cycleD J) S.C₁)) :
    ∃ (S' : ReducedChordSystem α q) (e₁' e₂' : Fin q ↪ α),
      S'.C₁ = S.C₁ ∧ S'.C₂ = S.C₂ ∧
      (∀ m : ℕ, ScenarioS2 S'.N S'.C₁ S'.C₂ m → ScenarioS2 S.N S.C₁ S.C₂ m) ∧
      (∀ J : Finset (Fin q), J.card = k →
        ¬ S'.N.IsCircuit (symmDiff (S'.cycleD J) S'.C₁)) ∧
      HasSubmatrixType₁ S' .lowerTri e₁' ∧
      HasSubmatrixType₂ S' .id e₂' := by
  have hsq : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
  have hq1 : 1 ≤ q := by omega
  have hkq : k ≤ q := by omega
  obtain ⟨f₁, τ₁, e₁, τ₂, r₂, e₂, hB₁, he₂, hB₂⟩ := extract_two_stage_matrices S hq1 hp
  let S₁ : ReducedChordSystem α (baloghBollobasBeta q) := S.subminor f₁
  have hnc₁ : ∀ J : Finset (Fin (baloghBollobasBeta q)), J.card = k →
      ¬ S₁.N.IsCircuit (symmDiff (S₁.cycleD J) S₁.C₁) := by
    intro J hJcard
    rw [S.subminor_isCircuit_symmDiff_C₁_iff f₁ J]
    exact hnc (J.map f₁) ((Finset.card_map f₁).trans hJcard)
  have hne : τ₁ ≠ τ₂ := claim_different_types S₁ hk_even hk2 hq hnc₁ hB₁ he₂ hB₂
  obtain ⟨ρ, e₁', e₂', hB₁', hB₂'⟩ := align_different_types S₁ hB₁ he₂ hB₂ hne
  let S₂ : ReducedChordSystem α q := S₁.subminor ρ
  have hnc₂ : ∀ J : Finset (Fin q), J.card = k →
      ¬ S₂.N.IsCircuit (symmDiff (S₂.cycleD J) S₂.C₁) := by
    intro J hJcard
    rw [S₁.subminor_isCircuit_symmDiff_C₁_iff ρ J]
    exact hnc₁ (J.map ρ) ((Finset.card_map ρ).trans hJcard)
  obtain ⟨hτ₁, hτ₂⟩ := obs_B₁_lowerTri_B₂_id_or_complId S₂ hk_even hk2 hkq hnc₂ hB₁' hne
  obtain ⟨S', hN_eq, hC₁_eq, hC₂_eq, -, hnc', hB₁_fin, hB₂_fin⟩ :=
    obs_reduce_to_lowerTri_and_id S₂ hk_even hnc₂ (hτ₁ ▸ hB₁') hB₂' hτ₂
  have hC₁_S : S'.C₁ = S.C₁ := hC₁_eq.trans ((S₁.subminor_C₁ ρ).trans (S.subminor_C₁ f₁))
  have hC₂_S : S'.C₂ = S.C₂ := hC₂_eq.trans ((S₁.subminor_C₂ ρ).trans (S.subminor_C₂ f₁))
  refine ⟨S', e₁', e₂', hC₁_S, hC₂_S, fun m hm ↦ ?_, hnc', hB₁_fin, hB₂_fin⟩
  rw [hN_eq, hC₁_eq, hC₂_eq] at hm
  exact S.subminor_scenarioS2 f₁ (S₁.subminor_scenarioS2 ρ hm)

end AlignmentAndObservations

end Papers.arxiv_2406_13861
