module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi
   Lai, "Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via
   Reliable Subset Reduction", arXiv:2412.21118 (v4), https://arxiv.org/abs/2412.21118v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.Stabilizer
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2412_21118.ApproximateDegenerate
public import Papers.arxiv_2412_21118.BPADOSD
public import Papers.arxiv_2412_21118.ReliabilityBP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extension to Circuit-Level Noise via Detector Error Models (DEM)

This module formalizes Section 6 (, lines 1301–1337) of Kung, Kuo, and Lai
(`arXiv:2412.21118v4`, `BPOSD_TIT_v4.4.tex`), extending the
quaternary $\mathrm{BP}_4$, $\mathrm{OSD}_4$-$w$, and $\mathrm{ADOSD}_4$ decoding framework from
code-capacity noise to circuit-level detector error models (DEMs) under standard Lean axioms.

## Main declarations

* `IsDEMValidEstimate`, `IsDEMLogicalError`, `isDEMLogicalError_iff_not_isDEMValidEstimate_or`:
  binary DEM syndrome validity and logical error classification for arbitrary DEM parity-check
  matrices `H_DEM` and logical observable matrices `L_DEM`.
* `demStabilizerCode`, `demLogicalMatrix`, `demEmbedError`, `demProjectError`,
  `demStabilizerCode_syndromeMatrix`, `demStabilizerCode_syndrome`,
  `demLogicalMatrix_mul_J_mulVec`, `isValidEstimate_demStabilizerCode_iff`,
  `isLogicalError_demStabilizerCode_iff`: unconditional embedding of arbitrary binary DEM matrices
  into `QuantumCode.StabilizerCode` as pure $Z$-type checks and pure $Z$-type logical operators,
  without requiring self-orthogonality or commutation of `H_DEM` or `L_DEM`.
* `demQuatInit`, `isQuatProbDist_demQuatInit`, `softReliabilityX_demQuatInit`,
  `softReliabilityZ_demQuatInit`, `quatHardDecision_demQuatInit`, `demErrorProb`, `demEmbedProb`,
  `sum_demErrorProb_eq_one`, `deltaADDScore_demStabilizerCode_demEmbedProb`: nonuniform DEM
  channel initialization (with $Z$-soft reliability identically `1`), product error probabilities,
  and induced $\delta$-ADD scores.
* `demOsd4Decode`, `demAdosd4Decode`, `demBp4Osd4Decode`, `demBp4Adosd4Decode`,
  `demOsd4Decode_valid`, `demAdosd4Decode_valid`, `demBp4Osd4Decode_valid`,
  `demBp4Adosd4Decode_valid`: DEM decoder pipelines and unconditional syndrome validity.
* `dem3CheckMatrix`, `dem3LogicalMatrix`, `dem3Prob`, `dem3_concrete_witness`: non-vacuous
  `3`-variable, `2`-check DEM witness whose rows overlap on a single bit.

## Source correspondence

Corresponds to `BPOSD_TIT_v4.4.tex` (`arXiv:2412.21118v4`):
*  (Section 6, L1301–1337):
  * Binary DEM logical error classification (, , L1321–1325):
    `IsDEMValidEstimate`, `IsDEMLogicalError`, and
    `isDEMLogicalError_iff_not_isDEMValidEstimate_or`.
  * Pure-$Z$ stabilizer embedding (L1330): `demStabilizerCode`, `demLogicalMatrix`,
    `demEmbedError`, `demProjectError`, `demStabilizerCode_syndrome`,
    `demLogicalMatrix_mul_J_mulVec`, `isValidEstimate_demStabilizerCode_iff`, and
    `isLogicalError_demStabilizerCode_iff`.
  * Nonuniform DEM prior $\mathbf{p}_{\mathrm{DEM}}$ (L1315, L1330, L1646): `demQuatInit`,
    `isQuatProbDist_demQuatInit`, `softReliabilityX_demQuatInit`, `softReliabilityZ_demQuatInit`,
    `quatHardDecision_demQuatInit`, `demErrorProb`, and `demEmbedProb`.
  * Decoder reuse without modification (L1329, L1648): `demOsd4Decode`, `demAdosd4Decode`,
    `demBp4Osd4Decode`, `demBp4Adosd4Decode`, and their `_valid` theorems.

## Implementation notes

In  and  (L1323–1324), the source writes $\Lambda$ on vectors
of length $N$ by analogy with symplectic equations (2)–(5), whereas L1647 writes
$\mathbf{H}_{\mathrm{DEM}} \mathbf{e}^\top$ directly. Here `IsDEMValidEstimate` and
`IsDEMLogicalError` use the dimensionally well-typed binary products `H_DEM *ᵥ _` and `L_DEM *ᵥ _`
on `ι → ZMod 2`, and `demStabilizerCode_syndrome` together with `demLogicalMatrix_mul_J_mulVec`
show exact agreement with the symplectic product `(M * Matrix.J ι (ZMod 2)) *ᵥ (demEmbedError _)`.
-/

public section

namespace Papers.arxiv_2412_21118

open Matrix

/-! ### Private `ZMod 2` and Pure-`Z` Block Matrix Utilities -/

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private theorem zmod2_vec_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 := by
  ext i
  exact zmod2_add_self (u i)

private theorem zmod2_vec_add_eq_zero_iff {α : Type*} (u v : α → ZMod 2) :
    u + v = 0 ↔ v = u := by
  constructor
  · intro h
    calc
      v = 0 + v := (zero_add v).symm
      _ = u + u + v := by rw [zmod2_vec_add_self]
      _ = u + (u + v) := add_assoc u u v
      _ = u + 0 := by rw [h]
      _ = u := add_zero u
  · rintro rfl
    exact zmod2_vec_add_self v

private def zTypeMatrix {σ ι : Type*} (M : Matrix σ ι (ZMod 2)) :
    Matrix σ (ι ⊕ ι) (ZMod 2) :=
  fun r c ↦ match c with | Sum.inl _ => 0 | Sum.inr i => M r i

private theorem zTypeMatrix_mul_J {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix σ ι (ZMod 2)) :
    zTypeMatrix M * Matrix.J ι (ZMod 2) =
      fun r c ↦ match c with | Sum.inl i => M r i | Sum.inr _ => 0 := by
  ext r (j | j)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, zTypeMatrix, ← QuantumCode.symplecticMatrix_def]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, zTypeMatrix, ← QuantumCode.symplecticMatrix_def]

private theorem zTypeMatrix_mul_J_mulVec {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix σ ι (ZMod 2)) (v : ι ⊕ ι → ZMod 2) :
    (zTypeMatrix M * Matrix.J ι (ZMod 2)) *ᵥ v = M *ᵥ (v ∘ Sum.inl) := by
  rw [zTypeMatrix_mul_J]
  ext r
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private theorem zTypeMatrix_mul_J_mul_transpose {σ τ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix σ ι (ZMod 2)) (N : Matrix τ ι (ZMod 2)) :
    zTypeMatrix M * Matrix.J ι (ZMod 2) * (zTypeMatrix N)ᵀ = 0 := by
  ext r s
  rw [Matrix.mul_apply, zTypeMatrix_mul_J, Fintype.sum_sum_type]
  simp [zTypeMatrix]

/-! ### Section 1: Binary DEM Decoding Notions -/

section DEMDecoding

variable {ι ρ κ : Type*} [Fintype ι]

/-- A binary DEM error estimate `eHat` is valid for a syndrome `s` relative to parity-check matrix
`H_DEM` when `H_DEM *ᵥ eHat = s`. -/
def IsDEMValidEstimate (H_DEM : Matrix ρ ι (ZMod 2)) (s : ρ → ZMod 2)
    (eHat : ι → ZMod 2) : Prop :=
  H_DEM *ᵥ eHat = s

/-- Characterization of `IsDEMValidEstimate`. -/
@[simp]
theorem isDEMValidEstimate_iff (H_DEM : Matrix ρ ι (ZMod 2)) (s : ρ → ZMod 2)
    (eHat : ι → ZMod 2) :
    IsDEMValidEstimate H_DEM s eHat ↔ H_DEM *ᵥ eHat = s := by
  rfl

/-- An estimate `eHat` for a true DEM error `e` causes a logical error relative to `H_DEM` and
logical observable matrix `L_DEM` when either `eHat` fails to match the syndrome of `e`
(`H_DEM *ᵥ (e + eHat) ≠ 0`) or `e + eHat` has trivial syndrome yet flips at least one monitored
logical observable (`L_DEM *ᵥ (e + eHat) ≠ 0`). -/
def IsDEMLogicalError (H_DEM : Matrix ρ ι (ZMod 2)) (L_DEM : Matrix κ ι (ZMod 2))
    (e eHat : ι → ZMod 2) : Prop :=
  H_DEM *ᵥ (e + eHat) ≠ 0 ∨ L_DEM *ᵥ (e + eHat) ≠ 0

/-- Characterization of `IsDEMLogicalError`. -/
theorem isDEMLogicalError_iff (H_DEM : Matrix ρ ι (ZMod 2)) (L_DEM : Matrix κ ι (ZMod 2))
    (e eHat : ι → ZMod 2) :
    IsDEMLogicalError H_DEM L_DEM e eHat ↔
      H_DEM *ᵥ (e + eHat) ≠ 0 ∨ L_DEM *ᵥ (e + eHat) ≠ 0 := by
  rfl

/-- Any DEM estimate failing to reproduce the syndrome of `e` causes a logical error. -/
theorem isDEMLogicalError_of_not_isDEMValidEstimate (H_DEM : Matrix ρ ι (ZMod 2))
    (L_DEM : Matrix κ ι (ZMod 2)) {e eHat : ι → ZMod 2}
    (h : ¬ IsDEMValidEstimate H_DEM (H_DEM *ᵥ e) eHat) :
    IsDEMLogicalError H_DEM L_DEM e eHat := by
  rw [isDEMLogicalError_iff]
  refine Or.inl fun hsyn ↦ h ?_
  rw [isDEMValidEstimate_iff]
  exact (zmod2_vec_add_eq_zero_iff (H_DEM *ᵥ e) (H_DEM *ᵥ eHat)).mp
    (by rw [← Matrix.mulVec_add]; exact hsyn)

/-- If no DEM logical error occurs, then `eHat` reproduces the syndrome of `e`. -/
theorem isDEMValidEstimate_of_not_isDEMLogicalError {H_DEM : Matrix ρ ι (ZMod 2)}
    {L_DEM : Matrix κ ι (ZMod 2)} {e eHat : ι → ZMod 2}
    (h : ¬ IsDEMLogicalError H_DEM L_DEM e eHat) :
    IsDEMValidEstimate H_DEM (H_DEM *ᵥ e) eHat :=
  Classical.byContradiction fun hinvalid ↦
    h (isDEMLogicalError_of_not_isDEMValidEstimate H_DEM L_DEM hinvalid)

/-- DEM logical error classification matching equations (17)–(18) together with invalid-syndrome
failure: `eHat` causes a DEM logical error if and only if either it is not a valid syndrome
estimate for `e`, or it is valid while `L_DEM *ᵥ (e + eHat) ≠ 0`. -/
theorem isDEMLogicalError_iff_not_isDEMValidEstimate_or (H_DEM : Matrix ρ ι (ZMod 2))
    (L_DEM : Matrix κ ι (ZMod 2)) (e eHat : ι → ZMod 2) :
    IsDEMLogicalError H_DEM L_DEM e eHat ↔
      ¬ IsDEMValidEstimate H_DEM (H_DEM *ᵥ e) eHat ∨
        (IsDEMValidEstimate H_DEM (H_DEM *ᵥ e) eHat ∧ L_DEM *ᵥ (e + eHat) ≠ 0) := by
  have hsyn : H_DEM *ᵥ (e + eHat) = 0 ↔ IsDEMValidEstimate H_DEM (H_DEM *ᵥ e) eHat := by
    rw [isDEMValidEstimate_iff, Matrix.mulVec_add, zmod2_vec_add_eq_zero_iff]
  rw [isDEMLogicalError_iff, ne_eq, hsyn]
  tauto

end DEMDecoding

/-! ### Section 2: Stabilizer-Formalism Embedding -/

section StabilizerEmbedding

/-- Embed an arbitrary binary DEM parity-check matrix `H_DEM` into `QuantumCode.StabilizerCode` by
treating its rows as pure `Z`-type stabilizer generators `[0 | H_DEM]`. Because all rows are
purely `Z`-type, symplectic commutativity holds unconditionally without any self-orthogonality
assumption on `H_DEM`. -/
def demStabilizerCode {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (H_DEM : Matrix ρ ι (ZMod 2)) : QuantumCode.StabilizerCode ι ρ where
  checkMatrix := fun r c ↦ match c with | Sum.inl _ => 0 | Sum.inr i => H_DEM r i
  comm := zTypeMatrix_mul_J_mul_transpose H_DEM H_DEM

/-- Definitional check-matrix formula for `demStabilizerCode`. -/
theorem demStabilizerCode_checkMatrix {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (H_DEM : Matrix ρ ι (ZMod 2)) :
    (demStabilizerCode H_DEM).checkMatrix =
      fun r c ↦ match c with | Sum.inl _ => 0 | Sum.inr i => H_DEM r i := by
  rfl

/-- Embed a binary DEM logical observable matrix `L_DEM` into the binary symplectic space by
treating its rows as pure `Z`-type logical operators `[0 | L_DEM]`. -/
def demLogicalMatrix {ι κ : Type*} (L_DEM : Matrix κ ι (ZMod 2)) :
    Matrix κ (ι ⊕ ι) (ZMod 2) :=
  fun r c ↦ match c with | Sum.inl _ => 0 | Sum.inr i => L_DEM r i

/-- Definitional formula for `demLogicalMatrix`. -/
theorem demLogicalMatrix_def {ι κ : Type*} (L_DEM : Matrix κ ι (ZMod 2)) :
    demLogicalMatrix L_DEM =
      fun r c ↦ match c with | Sum.inl _ => 0 | Sum.inr i => L_DEM r i := by
  rfl

/-- Embed a binary DEM error vector `e : ι → ZMod 2` into `ι ⊕ ι → ZMod 2` as a pure `X`-type
vector `Sum.elim e 0`. -/
def demEmbedError {ι : Type*} (e : ι → ZMod 2) : ι ⊕ ι → ZMod 2 :=
  Sum.elim e 0

/-- Definitional formula for `demEmbedError`. -/
theorem demEmbedError_def {ι : Type*} (e : ι → ZMod 2) :
    demEmbedError e = Sum.elim e 0 := by
  rfl

@[simp]
theorem demEmbedError_inl {ι : Type*} (e : ι → ZMod 2) (i : ι) :
    demEmbedError e (Sum.inl i) = e i := by
  rfl

@[simp]
theorem demEmbedError_inr {ι : Type*} (e : ι → ZMod 2) (i : ι) :
    demEmbedError e (Sum.inr i) = 0 := by
  rfl

@[simp]
theorem demEmbedError_zero {ι : Type*} :
    demEmbedError (0 : ι → ZMod 2) = 0 := by
  ext (i | i) <;> rfl

@[simp]
theorem demEmbedError_add {ι : Type*} (e₁ e₂ : ι → ZMod 2) :
    demEmbedError (e₁ + e₂) = demEmbedError e₁ + demEmbedError e₂ := by
  ext (i | i) <;> simp

/-- Project a binary symplectic vector `v : ι ⊕ ι → ZMod 2` onto its `X`-block `v ∘ Sum.inl`. -/
def demProjectError {ι : Type*} (v : ι ⊕ ι → ZMod 2) : ι → ZMod 2 :=
  v ∘ Sum.inl

/-- Definitional formula for `demProjectError`. -/
theorem demProjectError_def {ι : Type*} (v : ι ⊕ ι → ZMod 2) :
    demProjectError v = v ∘ Sum.inl := by
  rfl

/-- Pointwise evaluation of `demProjectError`. -/
theorem demProjectError_apply {ι : Type*} (v : ι ⊕ ι → ZMod 2) (i : ι) :
    demProjectError v i = v (Sum.inl i) := by
  rfl

@[simp]
theorem demProjectError_demEmbedError {ι : Type*} (e : ι → ZMod 2) :
    demProjectError (demEmbedError e) = e := by
  ext i
  rfl

@[simp]
theorem demProjectError_zero {ι : Type*} :
    demProjectError (0 : ι ⊕ ι → ZMod 2) = 0 := by
  rfl

@[simp]
theorem demProjectError_add {ι : Type*} (v₁ v₂ : ι ⊕ ι → ZMod 2) :
    demProjectError (v₁ + v₂) = demProjectError v₁ + demProjectError v₂ := by
  rfl

/-- Every vector in the stabilizer subspace of `demStabilizerCode H_DEM` has vanishing
`X`-projection. -/
theorem demProjectError_eq_zero_of_mem_stabilizerSpace {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ι] {H_DEM : Matrix ρ ι (ZMod 2)} {g : ι ⊕ ι → ZMod 2}
    (hg : g ∈ (demStabilizerCode H_DEM).stabilizerSpace) :
    demProjectError g = 0 := by
  obtain ⟨a, ha⟩ := (QuantumCode.StabilizerCode.mem_stabilizerSpace_iff _).mp hg
  ext i
  have hi := congrFun ha (Sum.inl i)
  simpa [demProjectError_apply, Matrix.vecMul, dotProduct, demStabilizerCode_checkMatrix] using
    hi.symm

/-- The syndrome matrix of `demStabilizerCode H_DEM` places `H_DEM` in the `Sum.inl` block and
vanishes on `Sum.inr`. -/
theorem demStabilizerCode_syndromeMatrix {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (H_DEM : Matrix ρ ι (ZMod 2)) :
    (demStabilizerCode H_DEM).syndromeMatrix =
      fun r c ↦ match c with | Sum.inl i => H_DEM r i | Sum.inr _ => 0 := by
  rw [QuantumCode.StabilizerCode.syndromeMatrix_def]
  exact zTypeMatrix_mul_J H_DEM

/-- The syndrome of any symplectic vector `v` under `demStabilizerCode H_DEM` equals
`H_DEM *ᵥ (demProjectError v)`. -/
theorem demStabilizerCode_syndrome {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (H_DEM : Matrix ρ ι (ZMod 2)) (v : ι ⊕ ι → ZMod 2) :
    (demStabilizerCode H_DEM).syndrome v = H_DEM *ᵥ (demProjectError v) := by
  rw [QuantumCode.StabilizerCode.syndrome_def, QuantumCode.StabilizerCode.syndromeMatrix_def]
  exact zTypeMatrix_mul_J_mulVec H_DEM v

/-- On an embedded DEM error `demEmbedError e`, the syndrome under `demStabilizerCode H_DEM`
equals `H_DEM *ᵥ e`. -/
theorem demStabilizerCode_syndrome_demEmbedError {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ι] (H_DEM : Matrix ρ ι (ZMod 2)) (e : ι → ZMod 2) :
    (demStabilizerCode H_DEM).syndrome (demEmbedError e) = H_DEM *ᵥ e := by
  rw [demStabilizerCode_syndrome, demProjectError_demEmbedError]

/-- The symplectic logical syndrome of any vector `v` against `demLogicalMatrix L_DEM` equals
`L_DEM *ᵥ (demProjectError v)`. -/
theorem demLogicalMatrix_mul_J_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L_DEM : Matrix κ ι (ZMod 2)) (v : ι ⊕ ι → ZMod 2) :
    (demLogicalMatrix L_DEM * Matrix.J ι (ZMod 2)) *ᵥ v = L_DEM *ᵥ (demProjectError v) :=
  zTypeMatrix_mul_J_mulVec L_DEM v

/-- On an embedded DEM error `demEmbedError e`, the symplectic logical syndrome against
`demLogicalMatrix L_DEM` equals `L_DEM *ᵥ e`. -/
theorem demLogicalMatrix_mul_J_mulVec_demEmbedError {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L_DEM : Matrix κ ι (ZMod 2)) (e : ι → ZMod 2) :
    (demLogicalMatrix L_DEM * Matrix.J ι (ZMod 2)) *ᵥ (demEmbedError e) = L_DEM *ᵥ e := by
  rw [demLogicalMatrix_mul_J_mulVec, demProjectError_demEmbedError]

/-- A symplectic estimate `v` is syndrome-valid for `demStabilizerCode H_DEM` and syndrome `s`
iff `demProjectError v` is a valid DEM estimate for `H_DEM` and `s`. -/
theorem isValidEstimate_demStabilizerCode_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ι] (H_DEM : Matrix ρ ι (ZMod 2)) (s : ρ → ZMod 2) (v : ι ⊕ ι → ZMod 2) :
    IsValidEstimate (demStabilizerCode H_DEM) s v ↔
      IsDEMValidEstimate H_DEM s (demProjectError v) := by
  rw [isValidEstimate_iff, demStabilizerCode_syndrome, isDEMValidEstimate_iff]

/-- A symplectic estimate `v` causes a stabilizer logical error for `demStabilizerCode H_DEM` and
`demLogicalMatrix L_DEM` on embedded error `demEmbedError e` iff `demProjectError v` causes a DEM
logical error relative to `e`. -/
theorem isLogicalError_demStabilizerCode_iff {ι ρ κ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ι] (H_DEM : Matrix ρ ι (ZMod 2)) (L_DEM : Matrix κ ι (ZMod 2))
    (e : ι → ZMod 2) (v : ι ⊕ ι → ZMod 2) :
    IsLogicalError (demStabilizerCode H_DEM) (demLogicalMatrix L_DEM) (demEmbedError e) v ↔
      IsDEMLogicalError H_DEM L_DEM e (demProjectError v) := by
  rw [isLogicalError_iff, isDEMLogicalError_iff, demStabilizerCode_syndrome,
    demLogicalMatrix_mul_J_mulVec, demProjectError_add, demProjectError_demEmbedError]

end StabilizerEmbedding

/-! ### Section 3: Nonuniform DEM Probability Vector and Quaternary Initialization -/

section DEMProbability

/-- Initial quaternary belief distribution for DEM error variable `i` with error probability
`p i`: `I ↦ 1 - p i`, `X ↦ p i`, `Y ↦ 0`, `Z ↦ 0`. -/
def demQuatInit {ι : Type*} (p : ι → ℝ) (i : ι) : QuatBelief
  | .I => 1 - p i | .X => p i | .Y => 0 | .Z => 0

@[simp]
theorem demQuatInit_I {ι : Type*} (p : ι → ℝ) (i : ι) : demQuatInit p i .I = 1 - p i := by
  rfl

@[simp]
theorem demQuatInit_X {ι : Type*} (p : ι → ℝ) (i : ι) : demQuatInit p i .X = p i := by
  rfl

@[simp]
theorem demQuatInit_Y {ι : Type*} (p : ι → ℝ) (i : ι) : demQuatInit p i .Y = 0 := by
  rfl

@[simp]
theorem demQuatInit_Z {ι : Type*} (p : ι → ℝ) (i : ι) : demQuatInit p i .Z = 0 := by
  rfl

/-- For `0 ≤ p i ≤ 1`, `demQuatInit p i` is a valid quaternary probability distribution. -/
theorem isQuatProbDist_demQuatInit {ι : Type*} {p : ι → ℝ} {i : ι}
    (h0 : 0 ≤ p i) (h1 : p i ≤ 1) :
    IsQuatProbDist (demQuatInit p i) := by
  rw [isQuatProbDist_iff]
  refine ⟨fun s ↦ ?_, by simp⟩
  cases s <;> simp <;> linarith

/-- The `X`-soft reliability of `demQuatInit p i` equals `max (p i) (1 - p i)`. -/
theorem softReliabilityX_demQuatInit {ι : Type*} (p : ι → ℝ) (i : ι) :
    softReliabilityX (demQuatInit p i) = max (p i) (1 - p i) := by
  rw [softReliabilityX_def]
  simp

/-- The `Z`-soft reliability of `demQuatInit p i` equals `1`, showing that every `Z` coordinate
achieves the maximum soft reliability `1`. -/
theorem softReliabilityZ_demQuatInit {ι : Type*} (p : ι → ℝ) (i : ι) :
    softReliabilityZ (demQuatInit p i) = 1 := by
  rw [softReliabilityZ_def]
  simp only [demQuatInit_Z, demQuatInit_Y, add_zero, demQuatInit_I, demQuatInit_X, sub_add_cancel]
  norm_num

/-- For `p i < 1 / 2`, the MAP hard decision of `demQuatInit p i` is the identity `.I`. -/
theorem quatHardDecision_demQuatInit {ι : Type*} {p : ι → ℝ} {i : ι} (hp : p i < 1 / 2) :
    quatHardDecision (demQuatInit p i) = .I := by
  rw [quatHardDecision_def]
  have hle1 : p i ≤ 1 - p i := by linarith
  have hle2 : 0 ≤ 1 - p i := by linarith
  have hmax : quatMax (demQuatInit p i) = 1 - p i := by
    rw [quatMax_def, demQuatInit_I, demQuatInit_X, demQuatInit_Y, demQuatInit_Z, max_self,
      max_eq_left hle1, max_eq_left hle2]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd (by rw [demQuatInit_I, hmax]) hne

/-- Any quaternary probability distribution supported on `{I, X}` reaches `Z`-soft reliability `1`
and yields a hard decision with vanishing `Z`-component. -/
theorem softReliabilityZ_eq_one_of_pureX {q : QuatBelief} (hq : IsQuatProbDist q)
    (hY : q .Y = 0) (hZ : q .Z = 0) :
    softReliabilityZ q = 1 ∧ pauliSymbolZ (quatHardDecision q) = 0 := by
  have hsum : q .I + q .X = 1 := by linarith [((isQuatProbDist_iff q).mp hq).2]
  have hsoft : softReliabilityZ q = 1 := by
    rw [softReliabilityZ_def, hZ, hY, add_zero, hsum]
    exact max_eq_right zero_le_one
  refine ⟨hsoft, ?_⟩
  have hmax_pos : 0 < quatMax q := by
    rw [quatMax_def]
    have h1 : (1 : ℝ) / 2 ≤ max (q .I) (q .X) := by
      rcases le_total (q .I) (q .X) with h | h
      · exact le_trans (by linarith) (le_max_right _ _)
      · exact le_trans (by linarith) (le_max_left _ _)
    exact lt_of_lt_of_le (by norm_num) (le_trans h1 (le_max_left _ _))
  have hIorX : quatHardDecision q = .I ∨ quatHardDecision q = .X := by
    have hval := quatHardDecision_apply_eq_quatMax q
    cases hhd : quatHardDecision q with
    | I => exact Or.inl rfl
    | X => exact Or.inr rfl
    | Y => rw [hhd, hY] at hval; exact absurd hval hmax_pos.ne
    | Z => rw [hhd, hZ] at hval; exact absurd hval hmax_pos.ne
  rcases hIorX with h | h <;> simp [h]

/-- Product probability of a binary DEM error vector `e : ι → ZMod 2` under independent error-class
probabilities `p : ι → ℝ`. -/
def demErrorProb {ι : Type*} [Fintype ι] (p : ι → ℝ) (e : ι → ZMod 2) : ℝ :=
  ∏ i : ι, if e i = 0 then 1 - p i else p i

/-- Definitional formula for `demErrorProb`. -/
theorem demErrorProb_def {ι : Type*} [Fintype ι] (p : ι → ℝ) (e : ι → ZMod 2) :
    demErrorProb p e = ∏ i : ι, if e i = 0 then 1 - p i else p i := by
  rfl

/-- Probability of the zero DEM error vector `0`. -/
@[simp]
theorem demErrorProb_zero {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    demErrorProb p 0 = ∏ i : ι, (1 - p i) := by
  simp [demErrorProb_def]

/-- For `0 ≤ p i ≤ 1`, `demErrorProb p e` is nonnegative. -/
theorem demErrorProb_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (e : ι → ZMod 2) :
    0 ≤ demErrorProb p e := by
  rw [demErrorProb_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact sub_nonneg.mpr (h1 i)
  · exact h0 i

/-- For `0 < p i < 1`, `demErrorProb p e` is strictly positive. -/
theorem demErrorProb_pos {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (h0 : ∀ i, 0 < p i) (h1 : ∀ i, p i < 1) (e : ι → ZMod 2) :
    0 < demErrorProb p e := by
  rw [demErrorProb_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs
  · exact sub_pos.mpr (h1 i)
  · exact h0 i

/-- The independent DEM error probabilities sum to `1` over all `e : ι → ZMod 2`. -/
theorem sum_demErrorProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ e : ι → ZMod 2, demErrorProb p e = 1 := by
  let f : ι → ZMod 2 → ℝ := fun i b ↦ if b = 0 then 1 - p i else p i
  have hsingle (i : ι) : ∑ b : ZMod 2, f i b = 1 := by
    have h2 : ∑ b : ZMod 2, f i b = f i 0 + f i 1 := Fin.sum_univ_two (f i)
    simp only [h2, f, ↓reduceIte, one_ne_zero]
    ring
  calc
    ∑ e : ι → ZMod 2, demErrorProb p e
        = ∑ e : ι → ZMod 2, ∏ i : ι, f i (e i) := rfl
    _ = ∏ i : ι, ∑ b : ZMod 2, f i b := (Fintype.prod_sum f).symm
    _ = ∏ _i : ι, (1 : ℝ) := Finset.prod_congr rfl fun i _ ↦ hsingle i
    _ = 1 := Finset.prod_const_one

/-- Embedded probability function on `ι ⊕ ι → ZMod 2` induced by a DEM probability vector
`p : ι → ℝ`, evaluating `demErrorProb p` on `demProjectError v`. -/
def demEmbedProb {ι : Type*} [Fintype ι] (p : ι → ℝ) (v : ι ⊕ ι → ZMod 2) : ℝ :=
  demErrorProb p (demProjectError v)

/-- Definitional formula for `demEmbedProb`. -/
theorem demEmbedProb_def {ι : Type*} [Fintype ι] (p : ι → ℝ) (v : ι ⊕ ι → ZMod 2) :
    demEmbedProb p v = demErrorProb p (demProjectError v) := by
  rfl

/-- Evaluating `demEmbedProb p` on `demEmbedError e` recovers `demErrorProb p e`. -/
@[simp]
theorem demEmbedProb_demEmbedError {ι : Type*} [Fintype ι] (p : ι → ℝ) (e : ι → ZMod 2) :
    demEmbedProb p (demEmbedError e) = demErrorProb p e := by
  rw [demEmbedProb_def, demProjectError_demEmbedError]

/-- For `0 ≤ p i ≤ 1`, `demEmbedProb p v` is nonnegative. -/
theorem demEmbedProb_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (v : ι ⊕ ι → ZMod 2) :
    0 ≤ demEmbedProb p v :=
  demErrorProb_nonneg h0 h1 _

/-- Shifting a symplectic vector by any stabilizer of `demStabilizerCode H_DEM` leaves
`demEmbedProb p` invariant. -/
theorem demEmbedProb_add_mem_stabilizerSpace {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ι] (H_DEM : Matrix ρ ι (ZMod 2)) (p : ι → ℝ) {v g : ι ⊕ ι → ZMod 2}
    (hg : g ∈ (demStabilizerCode H_DEM).stabilizerSpace) :
    demEmbedProb p (v + g) = demEmbedProb p v := by
  rw [demEmbedProb_def, demEmbedProb_def, demProjectError_add,
    demProjectError_eq_zero_of_mem_stabilizerSpace hg, add_zero]

/-- On `demStabilizerCode H_DEM`, the `δ`-ADD score under `demEmbedProb p` equals
`#(stabilizerBall (demStabilizerCode H_DEM) δ) * demErrorProb p (demProjectError v)`. -/
theorem deltaADDScore_demStabilizerCode_demEmbedProb {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ι] (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (v : ι ⊕ ι → ZMod 2) :
    deltaADDScore (demStabilizerCode H_DEM) δ (demEmbedProb p) v =
      ((stabilizerBall (demStabilizerCode H_DEM) δ).card : ℝ) *
        demErrorProb p (demProjectError v) := by
  rw [deltaADDScore_def]
  have hcon : ∀ g ∈ stabilizerBall (demStabilizerCode H_DEM) δ,
      demEmbedProb p (v + g) = demErrorProb p (demProjectError v) := fun g hg ↦
    demEmbedProb_add_mem_stabilizerSpace H_DEM p ((mem_stabilizerBall_iff _ _).mp hg).1
  rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]

end DEMProbability

/-! ### Section 4: DEM Decoder Wrappers and Unconditional Syndrome Soundness -/

section DEMDecoders

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- DEM $\mathrm{OSD}_4$-$w$ decoder obtained by running `osd4Decode` on `demStabilizerCode H_DEM`
with `demEmbedProb p` and `demEmbedError eTilde`, and projecting via `demProjectError`. -/
noncomputable def demOsd4Decode (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (s : ρ → ZMod 2) (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι → ZMod 2) (w : ℕ) :
    ι → ZMod 2 :=
  demProjectError
    (osd4Decode (demStabilizerCode H_DEM) δ (demEmbedProb p) s η q (demEmbedError eTilde) w)

/-- Definitional equation for `demOsd4Decode`. -/
theorem demOsd4Decode_def (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (s : ρ → ZMod 2) (η : ι → ℤ) (q : ι → QuatBelief) (eTilde : ι → ZMod 2) (w : ℕ) :
    demOsd4Decode H_DEM δ p s η q eTilde w =
      demProjectError
        (osd4Decode (demStabilizerCode H_DEM) δ (demEmbedProb p) s η q
          (demEmbedError eTilde) w) := by
  rfl

/-- Unconditional syndrome soundness of `demOsd4Decode`. -/
theorem demOsd4Decode_valid (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    {s : ρ → ZMod 2} (hs : ∃ e0, H_DEM *ᵥ e0 = s) (η : ι → ℤ) (q : ι → QuatBelief)
    (eTilde : ι → ZMod 2) (w : ℕ) :
    IsDEMValidEstimate H_DEM s (demOsd4Decode H_DEM δ p s η q eTilde w) := by
  obtain ⟨e0, he0⟩ := hs
  have hsQ : ∃ v0, (demStabilizerCode H_DEM).syndrome v0 = s :=
    ⟨demEmbedError e0, by rw [demStabilizerCode_syndrome_demEmbedError, he0]⟩
  rw [demOsd4Decode_def, ← isValidEstimate_demStabilizerCode_iff]
  exact (osd4Decode_valid_and_optimal (demStabilizerCode H_DEM) δ (demEmbedProb p) hsQ η q
    (demEmbedError eTilde) w).1

/-- DEM $\mathrm{ADOSD}_4$ decoder obtained by running `adosd4Decode` on `demStabilizerCode H_DEM`
with `demEmbedProb p` and `demEmbedError e`, and projecting via `demProjectError`. -/
noncomputable def demAdosd4Decode (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ) (η : ι → ℤ) (q : ι → QuatBelief) (e : ι → ZMod 2)
    (Γ wBackup : ℕ) : ι → ZMod 2 :=
  demProjectError
    (adosd4Decode (demStabilizerCode H_DEM) δ (demEmbedProb p) s T θ η q (demEmbedError e)
      Γ wBackup)

/-- Definitional equation for `demAdosd4Decode`. -/
theorem demAdosd4Decode_def (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ) (η : ι → ℤ) (q : ι → QuatBelief) (e : ι → ZMod 2)
    (Γ wBackup : ℕ) :
    demAdosd4Decode H_DEM δ p s T θ η q e Γ wBackup =
      demProjectError
        (adosd4Decode (demStabilizerCode H_DEM) δ (demEmbedProb p) s T θ η q (demEmbedError e)
          Γ wBackup) := by
  rfl

/-- Unconditional syndrome soundness of `demAdosd4Decode`. -/
theorem demAdosd4Decode_valid (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    {s : ρ → ZMod 2} (hs : ∃ e0, H_DEM *ᵥ e0 = s) (T : ℕ) (θ : ℝ) (η : ι → ℤ)
    (q : ι → QuatBelief) (e : ι → ZMod 2) (Γ wBackup : ℕ) :
    IsDEMValidEstimate H_DEM s (demAdosd4Decode H_DEM δ p s T θ η q e Γ wBackup) := by
  obtain ⟨e0, he0⟩ := hs
  have hsQ : ∃ v0, (demStabilizerCode H_DEM).syndrome v0 = s :=
    ⟨demEmbedError e0, by rw [demStabilizerCode_syndrome_demEmbedError, he0]⟩
  rw [demAdosd4Decode_def, ← isValidEstimate_demStabilizerCode_iff]
  exact (adosd4Decode_valid_and_optimal (demStabilizerCode H_DEM) δ (demEmbedProb p) hsQ T θ η q
    (demEmbedError e) Γ wBackup).1

/-- Two-stage DEM $\mathrm{BP}_4 + \mathrm{OSD}_4$-$w$ decoder obtained by running `bp4Osd4Decode`
on `demStabilizerCode H_DEM` and projecting via `demProjectError`. -/
noncomputable def demBp4Osd4Decode (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (s : ρ → ZMod 2) (T : ℕ) (update : (ι → QuatBelief) → (ι → QuatBelief))
    (hardDec : QuatBelief → PauliSymbol) (w : ℕ) : ι → ZMod 2 :=
  demProjectError
    (bp4Osd4Decode (demStabilizerCode H_DEM) δ (demEmbedProb p) s T update hardDec w)

/-- Definitional equation for `demBp4Osd4Decode`. -/
theorem demBp4Osd4Decode_def (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (s : ρ → ZMod 2) (T : ℕ) (update : (ι → QuatBelief) → (ι → QuatBelief))
    (hardDec : QuatBelief → PauliSymbol) (w : ℕ) :
    demBp4Osd4Decode H_DEM δ p s T update hardDec w =
      demProjectError
        (bp4Osd4Decode (demStabilizerCode H_DEM) δ (demEmbedProb p) s T update hardDec w) := by
  rfl

/-- Unconditional syndrome soundness of `demBp4Osd4Decode`. -/
theorem demBp4Osd4Decode_valid (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    {s : ρ → ZMod 2} (hs : ∃ e0, H_DEM *ᵥ e0 = s) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (w : ℕ) :
    IsDEMValidEstimate H_DEM s (demBp4Osd4Decode H_DEM δ p s T update hardDec w) := by
  obtain ⟨e0, he0⟩ := hs
  have hsQ : ∃ v0, (demStabilizerCode H_DEM).syndrome v0 = s :=
    ⟨demEmbedError e0, by rw [demStabilizerCode_syndrome_demEmbedError, he0]⟩
  rw [demBp4Osd4Decode_def, ← isValidEstimate_demStabilizerCode_iff]
  exact bp4Osd4Decode_valid (demStabilizerCode H_DEM) δ (demEmbedProb p) hsQ T update hardDec w

/-- Two-stage DEM $\mathrm{BP}_4 + \mathrm{ADOSD}_4$ decoder obtained by running
`bp4Adosd4Decode` on `demStabilizerCode H_DEM` and projecting via `demProjectError`. -/
noncomputable def demBp4Adosd4Decode (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ) (update : (ι → QuatBelief) → (ι → QuatBelief))
    (hardDec : QuatBelief → PauliSymbol) (Γ wBackup : ℕ) : ι → ZMod 2 :=
  demProjectError
    (bp4Adosd4Decode (demStabilizerCode H_DEM) δ (demEmbedProb p) s T θ update hardDec Γ wBackup)

/-- Definitional equation for `demBp4Adosd4Decode`. -/
theorem demBp4Adosd4Decode_def (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    (s : ρ → ZMod 2) (T : ℕ) (θ : ℝ) (update : (ι → QuatBelief) → (ι → QuatBelief))
    (hardDec : QuatBelief → PauliSymbol) (Γ wBackup : ℕ) :
    demBp4Adosd4Decode H_DEM δ p s T θ update hardDec Γ wBackup =
      demProjectError
        (bp4Adosd4Decode (demStabilizerCode H_DEM) δ (demEmbedProb p) s T θ update hardDec
          Γ wBackup) := by
  rfl

/-- Unconditional syndrome soundness of `demBp4Adosd4Decode`. -/
theorem demBp4Adosd4Decode_valid (H_DEM : Matrix ρ ι (ZMod 2)) (δ : ℕ) (p : ι → ℝ)
    {s : ρ → ZMod 2} (hs : ∃ e0, H_DEM *ᵥ e0 = s) (T : ℕ) (θ : ℝ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (Γ wBackup : ℕ) :
    IsDEMValidEstimate H_DEM s
      (demBp4Adosd4Decode H_DEM δ p s T θ update hardDec Γ wBackup) := by
  obtain ⟨e0, he0⟩ := hs
  have hsQ : ∃ v0, (demStabilizerCode H_DEM).syndrome v0 = s :=
    ⟨demEmbedError e0, by rw [demStabilizerCode_syndrome_demEmbedError, he0]⟩
  rw [demBp4Adosd4Decode_def, ← isValidEstimate_demStabilizerCode_iff]
  exact bp4Adosd4Decode_valid (demStabilizerCode H_DEM) δ (demEmbedProb p) hsQ T θ update
    hardDec Γ wBackup

end DEMDecoders

/-! ### Section 5: Non-Vacuous Concrete `3`-Variable, `2`-Check DEM Witness -/

section ConcreteWitness

/-- Concrete `2 × 3` binary DEM parity-check matrix whose rows (`[1, 1, 0]` and `[0, 1, 1]`)
overlap on a single variable (coordinate `1`). -/
def dem3CheckMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 | 0, 1 | 1, 1 | 1, 2 => 1
    | _, _ => 0

/-- Definitional equation for `dem3CheckMatrix`. -/
theorem dem3CheckMatrix_def :
    dem3CheckMatrix = Matrix.of fun r c ↦ match r, c with
      | 0, 0 | 0, 1 | 1, 1 | 1, 2 => 1
      | _, _ => 0 := by
  rfl

/-- Concrete `1 × 3` binary DEM logical observable matrix `[1, 0, 0]`. -/
def dem3LogicalMatrix : Matrix (Fin 1) (Fin 3) (ZMod 2) :=
  Matrix.of fun _ c ↦ match c with
    | 0 => 1
    | _ => 0

/-- Definitional equation for `dem3LogicalMatrix`. -/
theorem dem3LogicalMatrix_def :
    dem3LogicalMatrix = Matrix.of fun _ c ↦ match c with
      | 0 => 1
      | _ => 0 := by
  rfl

/-- Nonuniform DEM error-class probability vector `![1 / 100, 1 / 50, 3 / 100]` on `Fin 3`. -/
noncomputable def dem3Prob : Fin 3 → ℝ :=
  ![1 / 100, 1 / 50, 3 / 100]

/-- Definitional equation for `dem3Prob`. -/
theorem dem3Prob_def : dem3Prob = ![1 / 100, 1 / 50, 3 / 100] := by
  rfl

/-- Non-vacuous concrete `3`-variable, `2`-check DEM witness on `dem3CheckMatrix`, whose rows
overlap on bit `1` (`dem3CheckMatrix * dem3CheckMatrixᵀ ≠ 0`), verifying `IsDEMValidEstimate`,
`IsDEMLogicalError`, quaternary DEM prior properties, and `demAdosd4Decode_valid`. -/
theorem dem3_concrete_witness :
    let eTrue : Fin 3 → ZMod 2 := ![1, 0, 0]
    let eAlt : Fin 3 → ZMod 2 := ![0, 1, 1]
    let s := dem3CheckMatrix *ᵥ eTrue
    let η : Fin 3 → ℤ := ![2, 6, 6]
    let q := demQuatInit dem3Prob
    dem3CheckMatrix * dem3CheckMatrixᵀ ≠ 0 ∧
      IsDEMValidEstimate dem3CheckMatrix s eTrue ∧
      IsDEMValidEstimate dem3CheckMatrix s eAlt ∧
      ¬ IsDEMLogicalError dem3CheckMatrix dem3LogicalMatrix eTrue eTrue ∧
      IsDEMLogicalError dem3CheckMatrix dem3LogicalMatrix eTrue eAlt ∧
      IsDEMLogicalError dem3CheckMatrix dem3LogicalMatrix eTrue 0 ∧
      (∀ i, IsQuatProbDist (q i) ∧ softReliabilityZ (q i) = 1 ∧ quatHardDecision (q i) = .I) ∧
      IsDEMValidEstimate dem3CheckMatrix s
        (demAdosd4Decode dem3CheckMatrix 0 dem3Prob s 5 (99 / 100) η q 0 4 2) := by
  intro eTrue eAlt s η q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    exact absurd (congrFun (congrFun h0 0) 1) (by rw [dem3CheckMatrix_def]; decide)
  · rfl
  · rw [isDEMValidEstimate_iff, dem3CheckMatrix_def]
    decide
  · rw [isDEMLogicalError_iff, dem3CheckMatrix_def, dem3LogicalMatrix_def]
    decide
  · rw [isDEMLogicalError_iff, dem3LogicalMatrix_def]
    exact Or.inr (by decide)
  · rw [isDEMLogicalError_iff, dem3CheckMatrix_def]
    exact Or.inl (by decide)
  · intro i
    have h0 : 0 ≤ dem3Prob i := by rw [dem3Prob_def]; fin_cases i <;> norm_num
    have hlt : dem3Prob i < 1 / 2 := by rw [dem3Prob_def]; fin_cases i <;> norm_num
    exact ⟨isQuatProbDist_demQuatInit h0 (by linarith), softReliabilityZ_demQuatInit dem3Prob i,
      quatHardDecision_demQuatInit hlt⟩
  · exact demAdosd4Decode_valid dem3CheckMatrix 0 dem3Prob ⟨eTrue, rfl⟩ 5 (99 / 100) η q 0 4 2

end ConcreteWitness

end Papers.arxiv_2412_21118
