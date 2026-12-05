module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2405_19891.PrelimCNOT

/-!
# Kraus Quantum Channels, Pauli Operators, Clifford Conjugation, and Pauli Channels

Formalization in Lean 4 under standard Lean axioms of noisy quantum channels in the Kraus
representation, single- and multi-qubit Pauli bases and Pauli groups, Clifford conjugation of Pauli
operators, and single- and multi-qubit Pauli and depolarizing channels.

## Main declarations

- `KrausChannel`, `KrausChannel.IsValid`, `KrausChannel.apply`, `KrausChannel.trace_apply`,
  `KrausChannel.posSemidef_apply`, `KrausChannel.isDensityMatrix_apply`, `KrausChannel.id`,
  `KrausChannel.ofUnitary`, `KrausChannel.comp`, `KrausChannel.tensor`,
  `KrausChannel.toLinearMap`, `KrausChannel.IsValid.isQuantumChannel` (bridged to
  `PaperLib.InformationTheory.QuantumEntropy.QuantumChannel`).
- `pauliBasisOne`, `pauliBasis`, `pauliLinearBasis`, `pauliGroup`, `mem_pauliGroup_iff`,
  `pauliGroup_eq_closure`, `trace_eq_zero_of_mem_pauliGroup_not_scalar`,
  `pauliBasis_eq_smul_quditPauliBasis`, `pauliGroupEquivQuditPauliGroup`,
  `pauliBasis_eq_pauliHermOp`, `pauliGroup_eq_matrix_pauliGroup`,
  `pauliGroupEquivMatrixPauliGroup` (bridged to
  `PaperLib.InformationTheory.QuantumCode.PauliStabilizer`), `clifford_conj_mem_pauliGroup`,
  `cliffordPauliPerm`, `cliffordPauliPerm_zero`, `clifford_conj_pauliBasis_action`.
- `PauliChannel`, `PauliChannel.IsValid`, `PauliChannel.ofSingleQubit`,
  `PauliChannel.toKrausChannel`, `PauliChannel.apply`, `IsDepolarizingChannel`,
  `PauliChannel.cliffordConj`, `PauliChannel.prob_cliffordConj`,
  `PauliChannel.prob_cliffordConj_zero`, `PauliChannel.apply_cliffordConj`,
  `PauliChannel.toKrausChannel_cliffordConj_apply`,
  `PauliChannel.isQuantumChannel_toKrausChannel`.

## Source correspondence

Corresponds to `scripts/2-newprelim.tex` (Section 2.4):
`def:channel`, `def:pauli`, `lem:traceless`, `def:singlequbit`, `def:multiequbit`, `lem: helper`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2405_19891

/-! ### Private List and Matrix Helpers -/

section Helpers
private lemma list_sum_map_add {α M : Type*} [AddCommMonoid M] (l : List α) (f g : α → M) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; abel
private lemma list_sum_map_smul {α R M : Type*} [Monoid R] [AddCommMonoid M] [DistribMulAction R M]
    (r : R) (l : List α) (f : α → M) : (l.map fun x ↦ r • f x).sum = r • (l.map f).sum := by
  induction l with | nil => simp | cons a t ih => simp [List.map_cons, List.sum_cons, ih, smul_add]
private lemma list_sum_map_mul_left {α R : Type*} [NonUnitalNonAssocSemiring R]
    (a : R) (l : List α) (f : α → R) : (l.map fun x ↦ a * f x).sum = a * (l.map f).sum := by
  induction l with | nil => simp | cons x t ih => simp [List.map_cons, List.sum_cons, ih, mul_add]
private lemma list_sum_map_mul_right {α R : Type*} [NonUnitalNonAssocSemiring R]
    (l : List α) (f : α → R) (b : R) : (l.map fun x ↦ f x * b).sum = (l.map f).sum * b := by
  induction l with | nil => simp | cons x t ih => simp [List.map_cons, List.sum_cons, ih, add_mul]
private lemma list_sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (l₁ : List α) (l₂ : α → List β) (f : β → M) :
    ((l₁.flatMap l₂).map f).sum = (l₁.map fun a ↦ ((l₂ a).map f).sum).sum := by
  induction l₁ with
  | nil => simp | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
private lemma list_sum_map_comm {α β M : Type*} [AddCommMonoid M]
    (l₁ : List α) (l₂ : List β) (f : α → β → M) :
    (l₁.map fun a ↦ (l₂.map fun b ↦ f a b).sum).sum =
      (l₂.map fun b ↦ (l₁.map fun a ↦ f a b).sum).sum := by
  induction l₁ with
  | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, list_sum_map_add]
private lemma trace_list_sum {m R : Type*} [Fintype m] [AddCommMonoid R]
    (l : List (Matrix m m R)) : l.sum.trace = (l.map Matrix.trace).sum := by
  induction l with | nil => simp | cons a t ih => simp [List.map_cons, List.sum_cons, ih]
private lemma list_sum_map_kronecker_left {α m n p q : Type*}
    (l : List α) (f : α → Matrix m n ℂ) (B : Matrix p q ℂ) :
    (l.map f).sum ⊗ₖ B = (l.map fun x ↦ f x ⊗ₖ B).sum := by
  induction l with
  | nil => simp | cons a t ih => simp [List.map_cons, List.sum_cons, ih, Matrix.add_kronecker]
private lemma list_sum_map_kronecker_right {α m n p q : Type*}
    (A : Matrix m n ℂ) (l : List α) (f : α → Matrix p q ℂ) :
    A ⊗ₖ (l.map f).sum = (l.map fun x ↦ A ⊗ₖ f x).sum := by
  induction l with
  | nil => simp | cons b t ih => simp [List.map_cons, List.sum_cons, ih, Matrix.kronecker_add]
private lemma piKronecker_smul {ι R : Type*} [Fintype ι] [CommSemiring R] {α : ι → Type*}
    (c : ι → R) (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix.piKronecker (fun i ↦ c i • M i) = (∏ i, c i) • Matrix.piKronecker M := by
  ext σ τ; simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]
private lemma zmod_two_sum (f : ZMod 2 → ℂ) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma fin4_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
end Helpers

/-! ### 1. Quantum Channels in Kraus Representation -/

section KrausChannels

/-- A quantum operation on `d × d` complex matrices given by a finite list of Kraus operators. -/
@[ext] structure KrausChannel (d : Type*) where
  /-- The list of Kraus operators defining the quantum operation. -/
  kraus : List (Matrix d d ℂ)

/-- Completeness predicate for a Kraus channel: `∑ k, M_kᴴ * M_k = 1`. -/
def KrausChannel.IsValid {d : Type*} [Fintype d] [DecidableEq d] (E : KrausChannel d) : Prop :=
  (E.kraus.map fun M ↦ Mᴴ * M).sum = 1
theorem KrausChannel.isValid_def {d : Type*} [Fintype d] [DecidableEq d] (E : KrausChannel d) :
    E.IsValid ↔ (E.kraus.map fun M ↦ Mᴴ * M).sum = 1 := by rfl
@[simp, grind =] theorem KrausChannel.isValid_iff {d : Type*} [Fintype d] [DecidableEq d]
    (E : KrausChannel d) : E.IsValid ↔ (E.kraus.map fun M ↦ Mᴴ * M).sum = 1 := by rfl

/-- Action of a Kraus channel on a matrix `ρ`: `E(ρ) = ∑ k, M_k * ρ * M_kᴴ`. -/
def KrausChannel.apply {d : Type*} [Fintype d] (E : KrausChannel d) (ρ : Matrix d d ℂ) :
    Matrix d d ℂ := (E.kraus.map fun M ↦ M * ρ * Mᴴ).sum
theorem KrausChannel.apply_def {d : Type*} [Fintype d] (E : KrausChannel d) (ρ : Matrix d d ℂ) :
    E.apply ρ = (E.kraus.map fun M ↦ M * ρ * Mᴴ).sum := by rfl
/-- Additivity of `KrausChannel.apply`. -/
theorem KrausChannel.apply_add {d : Type*} [Fintype d] (E : KrausChannel d) (ρ σ : Matrix d d ℂ) :
    E.apply (ρ + σ) = E.apply ρ + E.apply σ := by
  simp only [KrausChannel.apply_def, Matrix.mul_add, Matrix.add_mul, list_sum_map_add]
/-- `ℂ`-homogeneity of `KrausChannel.apply`. -/
theorem KrausChannel.apply_smul {d : Type*} [Fintype d] (E : KrausChannel d)
    (c : ℂ) (ρ : Matrix d d ℂ) : E.apply (c • ρ) = c • E.apply ρ := by
  simp only [KrausChannel.apply_def, Matrix.mul_smul, Matrix.smul_mul, list_sum_map_smul]
@[simp] theorem KrausChannel.apply_zero {d : Type*} [Fintype d] (E : KrausChannel d) :
    E.apply 0 = 0 := by simpa using E.apply_smul 0 0
/-- `KrausChannel.apply` commutes with conjugate transposition. -/
theorem KrausChannel.apply_conjTranspose {d : Type*} [Fintype d] (E : KrausChannel d)
    (ρ : Matrix d d ℂ) : (E.apply ρ)ᴴ = E.apply ρᴴ := by
  rw [KrausChannel.apply_def, KrausChannel.apply_def]; induction E.kraus with
  | nil => simp
  | cons M t ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    rw [ih, Matrix.mul_assoc]
/-- `KrausChannel.apply` preserves Hermiticity. -/
theorem KrausChannel.isHermitian_apply {d : Type*} [Fintype d] (E : KrausChannel d)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) : (E.apply ρ).IsHermitian := by
  rw [Matrix.IsHermitian, E.apply_conjTranspose, hρ.eq]
/-- A valid (trace-preserving) Kraus channel preserves matrix trace. -/
theorem KrausChannel.trace_apply {d : Type*} [Fintype d] [DecidableEq d]
    {E : KrausChannel d} (hE : E.IsValid) (ρ : Matrix d d ℂ) : (E.apply ρ).trace = ρ.trace := by
  rw [KrausChannel.apply_def, trace_list_sum, List.map_map, Function.comp_def]
  have hcyc : (E.kraus.map fun M ↦ (M * ρ * Mᴴ).trace).sum =
      (E.kraus.map fun M ↦ (Mᴴ * M * ρ).trace).sum := by
    congr 1; exact List.map_congr_left fun M _ ↦ Matrix.trace_mul_cycle M ρ Mᴴ
  rw [hcyc, ← Function.comp_def Matrix.trace, ← List.map_map, ← trace_list_sum,
    list_sum_map_mul_right E.kraus (fun M ↦ Mᴴ * M) ρ,
    (KrausChannel.isValid_iff E).mp hE, Matrix.one_mul]
/-- Every Kraus channel maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem KrausChannel.posSemidef_apply {d : Type*} [Fintype d] (E : KrausChannel d)
    {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) : (E.apply ρ).PosSemidef := by
  rw [KrausChannel.apply_def]; induction E.kraus with
  | nil => simp [Matrix.PosSemidef.zero]
  | cons M t ih =>
    simp only [List.map_cons, List.sum_cons]; exact (hρ.mul_mul_conjTranspose_same M).add ih
/-- A valid Kraus channel maps density matrices to density matrices. -/
theorem KrausChannel.isDensityMatrix_apply {d : Type*} [Fintype d] [DecidableEq d]
    {E : KrausChannel d} (hE : E.IsValid) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    (E.apply ρ).IsDensityMatrix := by
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨E.posSemidef_apply hρ.posSemidef, (E.trace_apply hE ρ).trans hρ.trace⟩

/-- The identity Kraus channel `ρ ↦ ρ`. -/
def KrausChannel.id (d : Type*) [DecidableEq d] : KrausChannel d where kraus := [1]
@[simp] theorem KrausChannel.kraus_id (d : Type*) [DecidableEq d] :
    (KrausChannel.id d).kraus = [1] := by rfl
@[simp] theorem KrausChannel.apply_id {d : Type*} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) :
    (KrausChannel.id d).apply ρ = ρ := by simp [KrausChannel.apply_def]
/-- The identity Kraus channel is valid. -/
theorem KrausChannel.isValid_id (d : Type*) [Fintype d] [DecidableEq d] :
    (KrausChannel.id d).IsValid := by simp [KrausChannel.isValid_iff]

/-- The Kraus channel associated to a matrix `U` via conjugation `ρ ↦ U * ρ * Uᴴ`. -/
def KrausChannel.ofUnitary {d : Type*} (U : Matrix d d ℂ) : KrausChannel d where kraus := [U]
@[simp] theorem KrausChannel.kraus_ofUnitary {d : Type*} (U : Matrix d d ℂ) :
    (KrausChannel.ofUnitary U).kraus = [U] := by rfl
@[simp] theorem KrausChannel.apply_ofUnitary {d : Type*} [Fintype d] (U ρ : Matrix d d ℂ) :
    (KrausChannel.ofUnitary U).apply ρ = U * ρ * Uᴴ := by simp [KrausChannel.apply_def]
/-- When `U` is unitary, `KrausChannel.ofUnitary U` is a valid quantum channel. -/
theorem KrausChannel.isValid_ofUnitary {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) : (KrausChannel.ofUnitary U).IsValid := by
  rw [KrausChannel.isValid_iff, KrausChannel.kraus_ofUnitary]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

/-- Sequential (horizontal) composition `E₁ ∘ E₀` of two Kraus channels on `d`. -/
def KrausChannel.comp {d : Type*} [Fintype d] (E₁ E₀ : KrausChannel d) : KrausChannel d where
  kraus := E₁.kraus.flatMap fun N ↦ E₀.kraus.map fun M ↦ N * M
@[simp] theorem KrausChannel.kraus_comp {d : Type*} [Fintype d] (E₁ E₀ : KrausChannel d) :
    (E₁.comp E₀).kraus = E₁.kraus.flatMap fun N ↦ E₀.kraus.map fun M ↦ N * M := by rfl
/-- Action of `KrausChannel.comp E₁ E₀` equals `E₁.apply (E₀.apply ρ)`. -/
theorem KrausChannel.apply_comp {d : Type*} [Fintype d] (E₁ E₀ : KrausChannel d)
    (ρ : Matrix d d ℂ) : (E₁.comp E₀).apply ρ = E₁.apply (E₀.apply ρ) := by
  rw [KrausChannel.apply_def, KrausChannel.kraus_comp, list_sum_map_flatMap]
  simp only [List.map_map, Function.comp_def, Matrix.conjTranspose_mul]
  rw [KrausChannel.apply_def, KrausChannel.apply_def]
  congr 1; refine List.map_congr_left fun N _ ↦ ?_
  have hassoc : (fun M : Matrix d d ℂ ↦ N * M * ρ * (Mᴴ * Nᴴ)) =
      fun M ↦ (N * (M * ρ * Mᴴ)) * Nᴴ := funext fun M ↦ by simp only [Matrix.mul_assoc]
  rw [hassoc, list_sum_map_mul_right E₀.kraus (fun M ↦ N * (M * ρ * Mᴴ)) Nᴴ,
    list_sum_map_mul_left N E₀.kraus (fun M ↦ M * ρ * Mᴴ)]
/-- Sequential composition of valid Kraus channels is valid. -/
theorem KrausChannel.isValid_comp {d : Type*} [Fintype d] [DecidableEq d]
    {E₁ E₀ : KrausChannel d} (h₁ : E₁.IsValid) (h₀ : E₀.IsValid) : (E₁.comp E₀).IsValid := by
  rw [KrausChannel.isValid_iff, KrausChannel.kraus_comp, list_sum_map_flatMap]
  simp only [List.map_map, Function.comp_def, Matrix.conjTranspose_mul]; rw [list_sum_map_comm]
  have hinner : (E₀.kraus.map fun M ↦ (E₁.kraus.map fun N ↦ Mᴴ * (Nᴴ * N) * M).sum).sum =
      (E₀.kraus.map fun M ↦ Mᴴ * M).sum := by
    congr 1; refine List.map_congr_left fun M _ ↦ ?_
    rw [list_sum_map_mul_right E₁.kraus (fun N ↦ Mᴴ * (Nᴴ * N)) M,
      list_sum_map_mul_left Mᴴ E₁.kraus (fun N ↦ Nᴴ * N),
      (KrausChannel.isValid_iff E₁).mp h₁, Matrix.mul_one]
  simp_rw [← Matrix.mul_assoc] at hinner ⊢; rw [hinner, (KrausChannel.isValid_iff E₀).mp h₀]

/-- Parallel (vertical) tensor product `E₀ ⊗ E₁` of two Kraus channels on `d₀ × d₁`. -/
def KrausChannel.tensor {d₀ d₁ : Type*} (E₀ : KrausChannel d₀) (E₁ : KrausChannel d₁) :
    KrausChannel (d₀ × d₁) where kraus := E₀.kraus.flatMap fun M ↦ E₁.kraus.map fun N ↦ M ⊗ₖ N
@[simp] theorem KrausChannel.kraus_tensor {d₀ d₁ : Type*}
    (E₀ : KrausChannel d₀) (E₁ : KrausChannel d₁) :
    (E₀.tensor E₁).kraus = E₀.kraus.flatMap fun M ↦ E₁.kraus.map fun N ↦ M ⊗ₖ N := by rfl
/-- Action of `KrausChannel.tensor E₀ E₁` on a product state `ρ₀ ⊗ₖ ρ₁`. -/
theorem KrausChannel.apply_tensor {d₀ d₁ : Type*} [Fintype d₀] [Fintype d₁]
    (E₀ : KrausChannel d₀) (E₁ : KrausChannel d₁) (ρ₀ : Matrix d₀ d₀ ℂ) (ρ₁ : Matrix d₁ d₁ ℂ) :
    (E₀.tensor E₁).apply (ρ₀ ⊗ₖ ρ₁) = E₀.apply ρ₀ ⊗ₖ E₁.apply ρ₁ := by
  rw [KrausChannel.apply_def, KrausChannel.kraus_tensor, list_sum_map_flatMap]
  have hinner : (E₀.kraus.map fun M ↦
      ((E₁.kraus.map fun N ↦ M ⊗ₖ N).map fun K ↦ K * (ρ₀ ⊗ₖ ρ₁) * Kᴴ).sum).sum =
      (E₀.kraus.map fun M ↦ (M * ρ₀ * Mᴴ) ⊗ₖ E₁.apply ρ₁).sum := by
    congr 1; refine List.map_congr_left fun M _ ↦ ?_; rw [List.map_map]
    have hM : (E₁.kraus.map ((fun K ↦ K * (ρ₀ ⊗ₖ ρ₁) * Kᴴ) ∘ fun N ↦ M ⊗ₖ N)).sum =
        (E₁.kraus.map fun N ↦ (M * ρ₀ * Mᴴ) ⊗ₖ (N * ρ₁ * Nᴴ)).sum := by
      congr 1; refine List.map_congr_left fun N _ ↦ ?_; dsimp only [Function.comp_apply]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [hM, ← list_sum_map_kronecker_right (M * ρ₀ * Mᴴ) E₁.kraus (fun N ↦ N * ρ₁ * Nᴴ),
      KrausChannel.apply_def]
  rw [hinner, ← list_sum_map_kronecker_left E₀.kraus (fun M ↦ M * ρ₀ * Mᴴ) (E₁.apply ρ₁),
    ← KrausChannel.apply_def]
/-- Parallel tensor product of valid Kraus channels is valid. -/
theorem KrausChannel.isValid_tensor {d₀ d₁ : Type*} [Fintype d₀] [DecidableEq d₀]
    [Fintype d₁] [DecidableEq d₁] {E₀ : KrausChannel d₀} {E₁ : KrausChannel d₁}
    (h₀ : E₀.IsValid) (h₁ : E₁.IsValid) : (E₀.tensor E₁).IsValid := by
  rw [KrausChannel.isValid_iff, KrausChannel.kraus_tensor, list_sum_map_flatMap]
  have hinner : (E₀.kraus.map fun M ↦
      ((E₁.kraus.map fun N ↦ M ⊗ₖ N).map fun K ↦ Kᴴ * K).sum).sum =
      (E₀.kraus.map fun M ↦ (Mᴴ * M) ⊗ₖ (1 : Matrix d₁ d₁ ℂ)).sum := by
    congr 1; refine List.map_congr_left fun M _ ↦ ?_; rw [List.map_map]
    have hM : (E₁.kraus.map ((fun K ↦ Kᴴ * K) ∘ fun N ↦ M ⊗ₖ N)).sum =
        (E₁.kraus.map fun N ↦ (Mᴴ * M) ⊗ₖ (Nᴴ * N)).sum := by
      congr 1; refine List.map_congr_left fun N _ ↦ ?_; dsimp only [Function.comp_apply]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [hM, ← list_sum_map_kronecker_right (Mᴴ * M) E₁.kraus (fun N ↦ Nᴴ * N),
      (KrausChannel.isValid_iff E₁).mp h₁]
  rw [hinner, ← list_sum_map_kronecker_left E₀.kraus (fun M ↦ Mᴴ * M) (1 : Matrix d₁ d₁ ℂ),
    (KrausChannel.isValid_iff E₀).mp h₀, Matrix.one_kronecker_one]

private lemma fin_length_sum_eq_list_sum {α M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → M) : (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by simp

/-- Canonical `ℂ`-linear map associated to a `KrausChannel d`. -/
noncomputable def KrausChannel.toLinearMap {d : Type*} [Fintype d] (E : KrausChannel d) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  ∑ i : Fin E.kraus.length, QuantumInformation.krausConjLinearMap E.kraus[i]

/-- Definitional expansion of `KrausChannel.toLinearMap`. -/
theorem KrausChannel.toLinearMap_def {d : Type*} [Fintype d] (E : KrausChannel d) :
    E.toLinearMap =
      ∑ i : Fin E.kraus.length, QuantumInformation.krausConjLinearMap E.kraus[i] := by rfl

/-- Evaluation of `KrausChannel.toLinearMap` agrees with `KrausChannel.apply`. -/
@[simp] theorem KrausChannel.toLinearMap_apply {d : Type*} [Fintype d]
    (E : KrausChannel d) (ρ : Matrix d d ℂ) : E.toLinearMap ρ = E.apply ρ := by
  rw [KrausChannel.toLinearMap_def, LinearMap.sum_apply, KrausChannel.apply_def]
  simp only [QuantumInformation.krausConjLinearMap_apply]
  exact fin_length_sum_eq_list_sum E.kraus (fun M ↦ M * ρ * Mᴴ)

/-- A valid `KrausChannel` induces a CPTP `QuantumInformation.IsQuantumChannel`. -/
theorem KrausChannel.IsValid.isQuantumChannel {d : Type*} [Fintype d] [DecidableEq d]
    {E : KrausChannel d} (hE : E.IsValid) :
    QuantumInformation.IsQuantumChannel E.toLinearMap :=
  QuantumInformation.isQuantumChannel_iff.mpr
    ⟨by
      rw [KrausChannel.toLinearMap_def]
      exact QuantumInformation.isCPMap_sum _ _ (fun _ _ ↦ QuantumInformation.isCPMap_conj _),
     fun X ↦ by rw [KrausChannel.toLinearMap_apply]; exact E.trace_apply hE X⟩

/-- `KrausChannel.toLinearMap` sends `KrausChannel.id d` to `LinearMap.id`. -/
theorem KrausChannel.toLinearMap_id (d : Type*) [Fintype d] [DecidableEq d] :
    (KrausChannel.id d).toLinearMap = LinearMap.id :=
  LinearMap.ext fun ρ ↦ by simp

/-- `KrausChannel.toLinearMap` sends `KrausChannel.ofUnitary U` to
`QuantumInformation.krausConjLinearMap U`. -/
theorem KrausChannel.toLinearMap_ofUnitary {d : Type*} [Fintype d] (U : Matrix d d ℂ) :
    (KrausChannel.ofUnitary U).toLinearMap = QuantumInformation.krausConjLinearMap U :=
  LinearMap.ext fun ρ ↦ by simp [QuantumInformation.krausConjLinearMap_apply]

/-- `KrausChannel.toLinearMap` preserves sequential composition of Kraus channels. -/
theorem KrausChannel.toLinearMap_comp {d : Type*} [Fintype d] (E₁ E₀ : KrausChannel d) :
    (E₁.comp E₀).toLinearMap = E₁.toLinearMap.comp E₀.toLinearMap :=
  LinearMap.ext fun ρ ↦ by simp [KrausChannel.apply_comp]

end KrausChannels

/-! ### 2. Single-Qubit and Multi-Qubit Pauli Basis, Pauli Group, and Clifford Conjugation -/

section PauliAndClifford

/-- Single-qubit Pauli basis `{I, X, Y, Z}` indexed by `Fin 4`. -/
noncomputable def pauliBasisOne : Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ
  | 0 => pauliI | 1 => pauliX | 2 => pauliY | 3 => pauliZ
@[simp] theorem pauliBasisOne_zero : pauliBasisOne 0 = 1 := by rfl
@[simp] theorem pauliBasisOne_one : pauliBasisOne 1 = pauliX := by rfl
@[simp] theorem pauliBasisOne_two : pauliBasisOne 2 = pauliY := by rfl
@[simp] theorem pauliBasisOne_three : pauliBasisOne 3 = pauliZ := by rfl
@[simp] theorem pauliBasisOne_conjTranspose (k : Fin 4) : (pauliBasisOne k)ᴴ = pauliBasisOne k := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp [isHermitian_pauliX.eq, isHermitian_pauliY.eq, isHermitian_pauliZ.eq]
@[simp] theorem pauliBasisOne_mul_self (k : Fin 4) : pauliBasisOne k * pauliBasisOne k = 1 := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp
/-- Every single-qubit Pauli basis matrix is unitary. -/
theorem pauliBasisOne_mem_unitaryGroup (k : Fin 4) :
    pauliBasisOne k ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliBasisOne_conjTranspose,
    pauliBasisOne_mul_self]
@[simp] theorem trace_pauliBasisOne (k : Fin 4) :
    (pauliBasisOne k).trace = if k = 0 then 2 else 0 := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp
@[simp] theorem trace_pauliBasisOne_mul (j k : Fin 4) :
    (pauliBasisOne j * pauliBasisOne k).trace = if j = k then 2 else 0 := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp [Matrix.trace, Matrix.mul_apply, zmod_two_sum]

private def pauliOneMulIdx : Fin 4 → Fin 4 → Fin 4
  | 0, k => k | j, 0 => j | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 3, 1 => 2 | 3, 2 => 1 | _, _ => 0
private def pauliOneMulPhase : Fin 4 → Fin 4 → ZMod 4
  | 0, _ => 0 | _, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 3
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 3, 1 => 1 | 3, 2 => 3 | _, _ => 0
private lemma pauliBasisOne_mul (j k : Fin 4) : pauliBasisOne j * pauliBasisOne k =
    (Complex.I ^ (pauliOneMulPhase j k).val) • pauliBasisOne (pauliOneMulIdx j k) := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    ext a b <;> rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [pauliOneMulPhase, pauliOneMulIdx, Matrix.mul_apply, zmod_two_sum,
      show (1 : ZMod 4).val = 1 from rfl, show (3 : ZMod 4).val = 3 from rfl]

/-- The `n`-qubit Pauli basis `ℬ_n` indexed by `Fin n → Fin 4`. -/
noncomputable def pauliBasis (n : ℕ) :
    (Fin n → Fin 4) → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  fun k ↦ Matrix.piKronecker fun j ↦ pauliBasisOne (k j)
theorem pauliBasis_def (n : ℕ) (k : Fin n → Fin 4) :
    pauliBasis n k = Matrix.piKronecker fun j ↦ pauliBasisOne (k j) := by rfl
@[simp, grind =] theorem pauliBasis_apply (n : ℕ) (k : Fin n → Fin 4) (y x : Fin n → ZMod 2) :
    pauliBasis n k y x = ∏ j : Fin n, pauliBasisOne (k j) (y j) (x j) := by
  rw [pauliBasis_def, Matrix.piKronecker_apply]
@[simp] theorem pauliBasis_zero (n : ℕ) : pauliBasis n 0 = 1 := by simp [pauliBasis_def]
@[simp] theorem pauliBasis_conjTranspose (n : ℕ) (k : Fin n → Fin 4) :
    (pauliBasis n k)ᴴ = pauliBasis n k := by
  rw [pauliBasis_def, Matrix.piKronecker_conjTranspose]; simp
@[simp] theorem pauliBasis_mul_self (n : ℕ) (k : Fin n → Fin 4) :
    pauliBasis n k * pauliBasis n k = 1 := by rw [pauliBasis_def, Matrix.piKronecker_mul]; simp
/-- Every `n`-qubit Pauli basis matrix belongs to `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`. -/
theorem pauliBasis_mem_unitaryGroup (n : ℕ) (k : Fin n → Fin 4) :
    pauliBasis n k ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliBasis_conjTranspose,
    pauliBasis_mul_self]
/-- Matrix trace of `pauliBasis n k`: `2^n` for `k = 0`, `0` for `k ≠ 0`. -/
@[simp] theorem trace_pauliBasis (n : ℕ) (k : Fin n → Fin 4) :
    (pauliBasis n k).trace = if k = 0 then ((2 ^ n : ℕ) : ℂ) else 0 := by
  rw [pauliBasis_def, Matrix.trace_piKronecker]; simp_rw [trace_pauliBasisOne]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
/-- Hilbert–Schmidt trace orthogonality `Tr[E_j E_k] = 2^n δ_{jk}` of `pauliBasis n`. -/
@[simp] theorem trace_pauliBasis_mul (n : ℕ) (j k : Fin n → Fin 4) :
    (pauliBasis n j * pauliBasis n k).trace = if j = k then ((2 ^ n : ℕ) : ℂ) else 0 := by
  rw [pauliBasis_def, pauliBasis_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  simp_rw [trace_pauliBasisOne_mul]; by_cases hjk : j = k
  · subst hjk; simp
  · rw [ite_eq_right hjk]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hjk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
/-- Injectivity of the `n`-qubit Pauli basis parameterization `pauliBasis n`. -/
theorem pauliBasis_injective (n : ℕ) : Function.Injective (pauliBasis n) := by
  intro j k hjk; by_contra hne; have htr := trace_pauliBasis_mul n j k
  rw [hjk, pauliBasis_mul_self, Matrix.trace_one, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, ite_eq_right hne] at htr
  exact (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)) htr
@[simp] theorem pauliBasis_eq_one_iff (n : ℕ) (k : Fin n → Fin 4) : pauliBasis n k = 1 ↔ k = 0 := by
  exact ⟨fun h ↦ pauliBasis_injective n (h.trans (pauliBasis_zero n).symm),
    fun h ↦ h ▸ pauliBasis_zero n⟩

private lemma complex_I_pow_mod_four (m : ℕ) : Complex.I ^ (m % 4) = Complex.I ^ m := by
  have h4 : Complex.I ^ 4 = 1 := by norm_num
  conv_rhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h4, one_pow, one_mul]
private lemma complex_I_pow_zmod_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, complex_I_pow_mod_four, pow_add]
private lemma star_complex_I_pow_zmod (a : ZMod 4) :
    star (Complex.I ^ a.val) = Complex.I ^ (-a).val := by
  have hsum : Complex.I ^ a.val * Complex.I ^ (-a).val = 1 := by
    rw [← complex_I_pow_zmod_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hunit : star (Complex.I ^ a.val) * Complex.I ^ a.val = 1 := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, neg_mul, Complex.I_mul_I,
      neg_neg, one_pow]
  calc star (Complex.I ^ a.val)
      = (star (Complex.I ^ a.val) * Complex.I ^ a.val) * Complex.I ^ (-a).val := by
          rw [mul_assoc, hsum, mul_one]
    _ = Complex.I ^ (-a).val := by rw [hunit, one_mul]
private lemma complex_I_pow_prod_univ {ι : Type*} [Fintype ι] (f : ι → ZMod 4) :
    (∏ i : ι, Complex.I ^ (f i).val) = Complex.I ^ (∑ i : ι, f i).val := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← complex_I_pow_zmod_add]
private lemma pauliBasis_mul (n : ℕ) (j k : Fin n → Fin 4) : pauliBasis n j * pauliBasis n k =
    (Complex.I ^ (∑ i : Fin n, pauliOneMulPhase (j i) (k i)).val) •
      pauliBasis n (fun i ↦ pauliOneMulIdx (j i) (k i)) := by
  rw [pauliBasis_def, pauliBasis_def, Matrix.piKronecker_mul]; simp_rw [pauliBasisOne_mul]
  rw [piKronecker_smul, complex_I_pow_prod_univ, ← pauliBasis_def]

/-- The `n`-qubit Pauli basis `pauliBasis n` bundled as a `ℂ`-linear basis. -/
noncomputable def pauliLinearBasis (n : ℕ) :
    Module.Basis (Fin n → Fin 4) ℂ (Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
  classical
  have hli : LinearIndependent ℂ (pauliBasis n) := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have htr : (pauliBasis n j * ∑ k : Fin n → Fin 4, c k • pauliBasis n k).trace = 0 := by
      rw [hc, Matrix.mul_zero, Matrix.trace_zero]
    rw [Finset.mul_sum, Matrix.trace_sum] at htr
    simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliBasis_mul, smul_eq_mul] at htr
    rw [Finset.sum_eq_single j] at htr
    · simp only [↓reduceIte] at htr
      exact (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero))
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  refine basisOfLinearIndependentOfCardEqFinrank hli ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_fin, show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
@[simp, grind =] theorem pauliLinearBasis_apply (n : ℕ) (k : Fin n → Fin 4) :
    pauliLinearBasis n k = pauliBasis n k := by classical simp [pauliLinearBasis]

/-- The `n`-qubit Pauli group `𝒫_n` as a subgroup of `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`. -/
def pauliGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) where
  carrier := {U | ∃ (c : ZMod 4) (k : Fin n → Fin 4), U.1 = (Complex.I ^ c.val) • pauliBasis n k}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro U₁ U₂ ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩
    refine ⟨c₁ + c₂ + ∑ i : Fin n, pauliOneMulPhase (k₁ i) (k₂ i),
      fun i ↦ pauliOneMulIdx (k₁ i) (k₂ i), ?_⟩
    change U₁.1 * U₂.1 = _
    rw [h₁, h₂, smul_mul_smul_comm, pauliBasis_mul, smul_smul, ← complex_I_pow_zmod_add,
      ← complex_I_pow_zmod_add]
  inv_mem' := by
    rintro U ⟨c, k, hU⟩; refine ⟨-c, k, ?_⟩; change U.1ᴴ = _
    rw [hU, Matrix.conjTranspose_smul, pauliBasis_conjTranspose, star_complex_I_pow_zmod]
theorem mem_pauliGroup_iff (n : ℕ) {U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ} :
    U ∈ pauliGroup n ↔ ∃ (c : ZMod 4) (k : Fin n → Fin 4),
      (U : Matrix _ _ ℂ) = (Complex.I ^ c.val) • pauliBasis n k := by rfl
/-- Every `n`-qubit Pauli basis operator belongs to `pauliGroup n`. -/
theorem pauliBasis_mem_pauliGroup (n : ℕ) (k : Fin n → Fin 4) :
    ⟨pauliBasis n k, pauliBasis_mem_unitaryGroup n k⟩ ∈ pauliGroup n := by exact ⟨0, k, by simp⟩
/-- Unitary witness `i • 1 ∈ unitaryGroup m ℂ` for the generator presentation of `pauliGroup`. -/
lemma complex_I_smul_one_mem_unitaryGroup (m : Type*) [Fintype m] [DecidableEq m] :
    Complex.I • (1 : Matrix m m ℂ) ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
    Complex.star_def, Complex.conj_I]; simp
/-- `pauliGroup n` is generated by `pauliBasis n` together with the scalar matrix `i • 1`. -/
theorem pauliGroup_eq_closure (n : ℕ) :
    pauliGroup n = Subgroup.closure
      ({U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ | ∃ k, (U : Matrix _ _ ℂ) = pauliBasis n k} ∪
        {⟨Complex.I • 1, complex_I_smul_one_mem_unitaryGroup (Fin n → ZMod 2)⟩}) := by
  apply le_antisymm
  · rintro U hU; obtain ⟨c, k, hmat⟩ := (mem_pauliGroup_iff n).mp hU
    let gI : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
      ⟨Complex.I • 1, complex_I_smul_one_mem_unitaryGroup (Fin n → ZMod 2)⟩
    let gB : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
      ⟨pauliBasis n k, pauliBasis_mem_unitaryGroup n k⟩
    let S := {W : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ |
      ∃ k, (W : Matrix _ _ ℂ) = pauliBasis n k} ∪ {gI}
    have hgI : gI ∈ Subgroup.closure S :=
      Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_singleton gI))
    have hgB : gB ∈ Subgroup.closure S := Subgroup.subset_closure (Set.mem_union_left _ ⟨k, rfl⟩)
    have heq : U = gI ^ c.val * gB := Subtype.ext (by
      change U.1 = (Complex.I • (1 : Matrix _ _ ℂ)) ^ c.val * pauliBasis n k
      rw [hmat, smul_pow, one_pow, smul_mul_assoc, one_mul])
    exact heq ▸ Subgroup.mul_mem _ (Subgroup.pow_mem _ hgI c.val) hgB
  · rw [Subgroup.closure_le]; rintro U (⟨k, hk⟩ | hI)
    · exact ⟨0, k, by simpa using hk⟩
    · rw [Set.mem_singleton_iff] at hI; subst hI
      exact ⟨1, 0, by simp [show (1 : ZMod 4).val = 1 from rfl]⟩
/-- Any element `Q ∈ pauliGroup n` not of the scalar form `i^c • 1` has trace `0`. -/
theorem trace_eq_zero_of_mem_pauliGroup_not_scalar (n : ℕ)
    {Q : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ} (hQ : Q ∈ pauliGroup n)
    (hnot : ∀ c : ZMod 4, (Q : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) ≠
      (Complex.I ^ c.val) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)) :
    (Q : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ).trace = 0 := by
  obtain ⟨c, k, hQk⟩ := (mem_pauliGroup_iff n).mp hQ
  have hk : k ≠ 0 := by rintro rfl; exact hnot c (by simpa using hQk)
  rw [hQk, Matrix.trace_smul, trace_pauliBasis, ite_eq_right hk, smul_zero]

/-! #### Bridge to `Matrix.quditPauliBasis` and `Matrix.quditPauliGroup` -/

/-- Canonical equivalence `(Fin n → Unit → ZMod 2) ≃ (Fin n → ZMod 2)` forgetting `Unit`. -/
def qubitUnitEquiv (n : ℕ) : (Fin n → Unit → ZMod 2) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ Equiv.funUnique Unit (ZMod 2)
/-- Canonical bijection `Fin 4 ≃ ZMod 2 × ZMod 2` sending `0, 1, 2, 3` (`I, X, Y, Z`) to
`(0, 0), (1, 0), (1, 1), (0, 1)`. -/
def pauliOneToWeyl : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1)
  invFun | (0, 0) => 0 | (1, 0) => 1 | (1, 1) => 2 | (0, 1) => 3
  left_inv k := by rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> rfl
@[simp] theorem pauliOneToWeyl_zero : pauliOneToWeyl 0 = (0, 0) := by rfl
@[simp] theorem pauliOneToWeyl_one : pauliOneToWeyl 1 = (1, 0) := by rfl
@[simp] theorem pauliOneToWeyl_two : pauliOneToWeyl 2 = (1, 1) := by rfl
@[simp] theorem pauliOneToWeyl_three : pauliOneToWeyl 3 = (0, 1) := by rfl
/-- Phase exponent in `ZMod 4` relating `pauliBasisOne k` to `Matrix.weylHeisenberg`. -/
def pauliOneWeylPhase : Fin 4 → ZMod 4 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0
/-- Equivalence `(Fin n → Fin 4) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2)` for `quditPauliBasis`. -/
def pauliIndexEquiv (n : ℕ) : (Fin n → Fin 4) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (Equiv.piCongrRight fun _ ↦ pauliOneToWeyl).trans (Equiv.arrowProdEquivProdArrow _ _ _)
private lemma pauliBasisOne_eq_weylHeisenberg (k : Fin 4) : pauliBasisOne k =
    (Complex.I ^ (pauliOneWeylPhase k).val) •
      Matrix.weylHeisenberg (pauliOneToWeyl k).1 (pauliOneToWeyl k).2 := by
  have hroot0 : WeylHeisenberg.rootOfUnity (0 : ZMod 2) = 1 := by
    simp [WeylHeisenberg.rootOfUnity_def]
  have hroot1 : WeylHeisenberg.rootOfUnity (1 : ZMod 2) = -1 := by
    rw [WeylHeisenberg.rootOfUnity_def, show (1 : ZMod 2).val = 1 from rfl]; push_cast
    rw [show (2 : ℂ) * Real.pi * Complex.I * 1 / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    ext a b <;> rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [pauliOneToWeyl, pauliOneWeylPhase, Matrix.weylHeisenberg_apply, hroot0, hroot1, h11,
      show (1 : ZMod 4).val = 1 from rfl]
/-- Trace-dual singleton basis over `ZMod 2` for `quditPauliBasis` and `quditPauliGroup`. -/
theorem isTraceDualBasisSingletonZModTwo :
    FiniteField.IsTraceDualBasis 2
      (Module.Basis.singleton Unit (ZMod 2)) (Module.Basis.singleton Unit (ZMod 2)) := by
  rw [FiniteField.isTraceDualBasis_def]; intro i j; obtain rfl := Subsingleton.elim i j; simp
private lemma quditHalfPhase_two_eq_I : Matrix.quditHalfPhase 2 = Complex.I := by
  rw [Matrix.quditHalfPhase_def]; push_cast; rw [mul_div_right_comm, Complex.exp_pi_div_two_mul_I]
/-- Bridge relating `pauliBasis n k` to `Matrix.quditPauliBasis` over `ZMod 2`. -/
theorem pauliBasis_eq_smul_quditPauliBasis (n : ℕ) (k : Fin n → Fin 4) :
    pauliBasis n k = (Complex.I ^ (∑ j : Fin n, pauliOneWeylPhase (k j)).val) •
      (Matrix.quditPauliBasis isTraceDualBasisSingletonZModTwo (Fin n)
        (pauliIndexEquiv n k)).submatrix (qubitUnitEquiv n).symm (qubitUnitEquiv n).symm := by
  rw [Matrix.quditPauliBasis_apply isTraceDualBasisSingletonZModTwo]; ext y x
  simp only [pauliBasis_apply, pauliBasisOne_eq_weylHeisenberg, Matrix.smul_apply,
    Matrix.submatrix_apply, Matrix.quditPauli_apply, Matrix.singleQuditPauli_apply,
    smul_eq_mul, Finset.prod_mul_distrib, complex_I_pow_prod_univ]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp [pauliIndexEquiv, qubitUnitEquiv]

private lemma submatrix_mem_unitaryGroup {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (e : m₂ ≃ m₁) (U : Matrix.unitaryGroup m₁ ℂ) :
    U.1.submatrix e e ∈ Matrix.unitaryGroup m₂ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
  ext a b; have hU := congr_fun₂ (Matrix.mem_unitaryGroup_iff.mp U.2) (e a) (e b)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, e.injective.eq_iff] at hU ⊢
  rw [Equiv.sum_comp e fun k ↦ U.1 (e a) k * star (U.1 (e b) k)]
  simpa [Matrix.star_eq_conjTranspose] using hU
private def unitarySubmatrixEquiv {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (e : m₁ ≃ m₂) :
    Matrix.unitaryGroup m₁ ℂ ≃* Matrix.unitaryGroup m₂ ℂ where
  toFun U := ⟨U.1.submatrix e.symm e.symm, submatrix_mem_unitaryGroup e.symm U⟩
  invFun V := ⟨V.1.submatrix e e, submatrix_mem_unitaryGroup e V⟩
  left_inv _ := Subtype.ext (by ext a b; simp)
  right_inv _ := Subtype.ext (by ext a b; simp)
  map_mul' U₁ U₂ := Subtype.ext (by
    ext a b; change (U₁.1 * U₂.1) (e.symm a) (e.symm b) = _; rw [Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm fun k ↦ U₁.1 (e.symm a) k * U₂.1 k (e.symm b)).symm)
/-- Group isomorphism identifying `pauliGroup n` with `Matrix.quditPauliGroup` over `ZMod 2`. -/
noncomputable def pauliGroupEquivQuditPauliGroup (n : ℕ) :
    pauliGroup n ≃* Matrix.quditPauliGroup
      (Module.Basis.singleton Unit (ZMod 2)) (Module.Basis.singleton Unit (ZMod 2)) (Fin n) := by
  let α := Module.Basis.singleton Unit (ZMod 2)
  let eU := (unitarySubmatrixEquiv (qubitUnitEquiv n)).symm
  have hmap : Subgroup.map eU.toMonoidHom (pauliGroup n) = Matrix.quditPauliGroup α α (Fin n) := by
    ext V; rw [Subgroup.mem_map]; constructor
    · rintro ⟨U, hU, rfl⟩; obtain ⟨c, k, hUk⟩ := (mem_pauliGroup_iff n).mp hU
      rw [Matrix.mem_quditPauliGroup_iff isTraceDualBasisSingletonZModTwo]
      refine ⟨c + ∑ j : Fin n, pauliOneWeylPhase (k j),
        (pauliIndexEquiv n k).1, (pauliIndexEquiv n k).2, ?_⟩
      have hpb := pauliBasis_eq_smul_quditPauliBasis n k
      rw [Matrix.quditPauliBasis_apply isTraceDualBasisSingletonZModTwo] at hpb
      have hsub := congrArg (fun M : Matrix _ _ ℂ ↦
        M.submatrix (qubitUnitEquiv n) (qubitUnitEquiv n)) (hUk.trans (by rw [hpb]))
      rw [Matrix.submatrix_smul, Matrix.submatrix_smul] at hsub
      simpa [eU, unitarySubmatrixEquiv, α, quditHalfPhase_two_eq_I, smul_smul,
        ← complex_I_pow_zmod_add] using hsub
    · intro hV; rw [Matrix.mem_quditPauliGroup_iff isTraceDualBasisSingletonZModTwo] at hV
      obtain ⟨r, a, b, hVmat⟩ := hV; let k := (pauliIndexEquiv n).symm (a, b)
      let c := r - ∑ j : Fin n, pauliOneWeylPhase (k j)
      refine ⟨eU.symm V, (mem_pauliGroup_iff n).mpr ⟨c, k, ?_⟩, eU.apply_symm_apply V⟩
      have hpb := pauliBasis_eq_smul_quditPauliBasis n k
      rw [Matrix.quditPauliBasis_apply isTraceDualBasisSingletonZModTwo,
        Equiv.apply_symm_apply] at hpb
      change V.1.submatrix (qubitUnitEquiv n).symm (qubitUnitEquiv n).symm = _
      rw [hVmat, Matrix.submatrix_smul, quditHalfPhase_two_eq_I, hpb, smul_smul,
        ← complex_I_pow_zmod_add]; simp [c, sub_add_cancel]
  exact (Subgroup.equivMapOfInjective (pauliGroup n) eU.toMonoidHom eU.injective).trans
    { toFun := fun x ↦ ⟨x.1, hmap ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hmap.symm ▸ x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

/-! #### Bridge to `Matrix.pauliHermOp` and `Matrix.pauliGroup` -/

/-- Bridge identifying `pauliI` with `Matrix.pauliI`. -/
theorem pauliI_eq_matrix_pauliI : pauliI = Matrix.pauliI :=
  pauliI_def.trans Matrix.pauliI_eq_one.symm

/-- Bridge identifying `pauliX` with `Matrix.pauliX`. -/
theorem pauliX_eq_matrix_pauliX : pauliX = Matrix.pauliX := by
  ext a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [pauliX_apply, Matrix.pauliX_entries.1]; simp
  · rw [pauliX_apply, Matrix.pauliX_entries.2.1]; simp
  · rw [pauliX_apply, Matrix.pauliX_entries.2.2.1]; simp
  · rw [pauliX_apply, Matrix.pauliX_entries.2.2.2]; simp

/-- Bridge identifying `pauliY` with `Matrix.pauliY`. -/
theorem pauliY_eq_matrix_pauliY : pauliY = Matrix.pauliY := by
  ext a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [pauliY_apply, Matrix.pauliY_entries.1]; simp
  · rw [pauliY_apply, Matrix.pauliY_entries.2.1]; simp
  · rw [pauliY_apply, Matrix.pauliY_entries.2.2.1]; simp
  · rw [pauliY_apply, Matrix.pauliY_entries.2.2.2]; simp

/-- Bridge identifying `pauliZ` with `Matrix.pauliZ`. -/
theorem pauliZ_eq_matrix_pauliZ : pauliZ = Matrix.pauliZ := by
  ext a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [pauliZ_apply, Matrix.pauliZ_entries.1]; simp
  · rw [pauliZ_apply, Matrix.pauliZ_entries.2.1]; simp
  · rw [pauliZ_apply, Matrix.pauliZ_entries.2.2.1]; simp
  · rw [pauliZ_apply, Matrix.pauliZ_entries.2.2.2]; simp

/-- Bridge identifying `pauliBasisOne k` with `Matrix.pauliHermSingle`. -/
theorem pauliBasisOne_eq_pauliHermSingle (k : Fin 4) :
    pauliBasisOne k = Matrix.pauliHermSingle (pauliOneToWeyl k).1 (pauliOneToWeyl k).2 := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simp
  · simp [pauliX_eq_matrix_pauliX]
  · simp [pauliY_eq_matrix_pauliY]
  · simp [pauliZ_eq_matrix_pauliZ]

/-- Bridge identifying `pauliBasis n k` with `Matrix.pauliHermOp`. -/
theorem pauliBasis_eq_pauliHermOp (n : ℕ) (k : Fin n → Fin 4) :
    pauliBasis n k = Matrix.pauliHermOp (pauliIndexEquiv n k).1 (pauliIndexEquiv n k).2 := by
  rw [pauliBasis_def, Matrix.pauliHermOp_def]
  congr 1
  funext j
  exact pauliBasisOne_eq_pauliHermSingle (k j)

/-- Bridge identifying `pauliGroup n` with `Matrix.pauliGroup (Fin n)` as subgroups of
`Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`. -/
theorem pauliGroup_eq_matrix_pauliGroup (n : ℕ) : pauliGroup n = Matrix.pauliGroup (Fin n) := by
  ext U
  rw [mem_pauliGroup_iff, Matrix.mem_pauliGroup_iff]
  have hI (m : ℕ) : Complex.I ^ m = Complex.I ^ (m : ZMod 4).val := by
    rw [ZMod.val_natCast, complex_I_pow_mod_four]
  constructor
  · rintro ⟨c, k, hU⟩
    let a := (pauliIndexEquiv n k).1
    let b := (pauliIndexEquiv n k).2
    let s : ZMod 4 := ((∑ i : Fin n, (a i * b i).val : ℕ) : ZMod 4)
    refine ⟨c + s, a, b, ?_⟩
    change (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) = _ at hU
    rw [hU, pauliBasis_eq_pauliHermOp, Matrix.pauliHermOp_eq_smul_pauliOp,
      hI (∑ i : Fin n, (a i * b i).val), smul_smul, ← complex_I_pow_zmod_add]
  · rintro ⟨r, a, b, hU⟩
    let k := (pauliIndexEquiv n).symm (a, b)
    have hk1 : (pauliIndexEquiv n k).1 = a :=
      congrArg Prod.fst ((pauliIndexEquiv n).apply_symm_apply (a, b))
    have hk2 : (pauliIndexEquiv n k).2 = b :=
      congrArg Prod.snd ((pauliIndexEquiv n).apply_symm_apply (a, b))
    let s : ZMod 4 := ((∑ i : Fin n, (a i * b i).val : ℕ) : ZMod 4)
    refine ⟨r - s, k, ?_⟩
    have hpb : pauliBasis n k = (Complex.I ^ s.val) • Matrix.pauliOp a b := by
      rw [pauliBasis_eq_pauliHermOp, hk1, hk2, Matrix.pauliHermOp_eq_smul_pauliOp,
        hI (∑ i : Fin n, (a i * b i).val)]
    rw [hU, hpb, smul_smul, ← complex_I_pow_zmod_add, sub_add_cancel]

/-- Membership equivalence between `pauliGroup n` and `Matrix.pauliGroup (Fin n)`. -/
theorem mem_pauliGroup_iff_mem_matrix_pauliGroup (n : ℕ)
    {U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ} :
    U ∈ pauliGroup n ↔ U ∈ Matrix.pauliGroup (Fin n) := by
  rw [pauliGroup_eq_matrix_pauliGroup]

/-- Group isomorphism identifying `pauliGroup n` with `Matrix.pauliGroup (Fin n)`. -/
noncomputable def pauliGroupEquivMatrixPauliGroup (n : ℕ) :
    pauliGroup n ≃* Matrix.pauliGroup (Fin n) :=
  MulEquiv.subgroupCongr (pauliGroup_eq_matrix_pauliGroup n)

/-- Definitional expansion of `pauliGroupEquivMatrixPauliGroup`. -/
theorem pauliGroupEquivMatrixPauliGroup_def (n : ℕ) :
    pauliGroupEquivMatrixPauliGroup n =
      MulEquiv.subgroupCongr (pauliGroup_eq_matrix_pauliGroup n) := by rfl

/-- `pauliGroupEquivMatrixPauliGroup` preserves the underlying unitary matrix. -/
@[simp] theorem coe_pauliGroupEquivMatrixPauliGroup (n : ℕ) (U : pauliGroup n) :
    ((pauliGroupEquivMatrixPauliGroup n U : Matrix.pauliGroup (Fin n)) :
      Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) = U := by rfl

/-- `(pauliGroupEquivMatrixPauliGroup n).symm` preserves the underlying unitary matrix. -/
@[simp] theorem coe_pauliGroupEquivMatrixPauliGroup_symm (n : ℕ)
    (U : Matrix.pauliGroup (Fin n)) :
    (((pauliGroupEquivMatrixPauliGroup n).symm U : pauliGroup n) :
      Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) = U := by rfl

/-! #### Clifford Group and Pauli Conjugation Invariance -/

private lemma subsystemLift_eq_piKronecker {n : ℕ} (U : Matrix (ZMod 2) (ZMod 2) ℂ) (q : Fin n) :
    Matrix.subsystemLift q U = Matrix.piKronecker fun j : Fin n ↦ if j = q then U else 1 := by
  ext σ τ; rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
  by_cases h : ∀ j, j ≠ q → σ j = τ j
  · rw [ite_eq_left h, Finset.prod_eq_single q]
    · simp
    · intro j _ hjq; simp [hjq, Matrix.one_apply, h j hjq]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  · rw [ite_eq_right h]; push Not at h; obtain ⟨j, hjq, hjne⟩ := h
    symm; exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_right hjq]; simp [hjne])
private lemma hadamardGate_conj_pauliBasisOne (r : Fin 4) : ∃ (c : ZMod 4) (r' : Fin 4),
    hadamardGate * pauliBasisOne r * hadamardGateᴴ = (Complex.I ^ c.val) • pauliBasisOne r' := by
  rw [isHermitian_hadamardGate.eq]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · refine ⟨0, 3, by ext a b; rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;> simp [Matrix.mul_apply, zmod_two_sum] <;>
      ring_nf <;> simp [h2]⟩
  · refine ⟨2, 2, by ext a b; rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;>
      simp [Matrix.mul_apply, zmod_two_sum, show (2 : ZMod 4).val = 2 from rfl] <;>
      ring_nf <;> simp [h2] <;> ring⟩
  · refine ⟨0, 1, by ext a b; rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;> simp [Matrix.mul_apply, zmod_two_sum] <;>
      ring_nf <;> simp [h2]⟩
private lemma phaseSGate_conj_pauliBasisOne (r : Fin 4) : ∃ (c : ZMod 4) (r' : Fin 4),
    phaseSGate * pauliBasisOne r * phaseSGateᴴ = (Complex.I ^ c.val) • pauliBasisOne r' := by
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · refine ⟨0, 2, by ext a b; rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;> simp [Matrix.mul_apply, zmod_two_sum]⟩
  · refine ⟨2, 1, by ext a b; rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;>
      simp [Matrix.mul_apply, zmod_two_sum, show (2 : ZMod 4).val = 2 from rfl]⟩
  · refine ⟨0, 3, by ext a b; rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;> simp [Matrix.mul_apply, zmod_two_sum]⟩
private lemma subsystemLift_conj_pauliBasis {n : ℕ} {U₁ : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hconj : ∀ r : Fin 4, ∃ (c : ZMod 4) (r' : Fin 4),
      U₁ * pauliBasisOne r * U₁ᴴ = (Complex.I ^ c.val) • pauliBasisOne r')
    (q : Fin n) (k : Fin n → Fin 4) : ∃ (c : ZMod 4) (k' : Fin n → Fin 4),
      Matrix.subsystemLift q U₁ * pauliBasis n k * (Matrix.subsystemLift q U₁)ᴴ =
        (Complex.I ^ c.val) • pauliBasis n k' := by
  obtain ⟨c, r', hr'⟩ := hconj (k q); refine ⟨c, Function.update k q r', ?_⟩
  rw [subsystemLift_eq_piKronecker, pauliBasis_def, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  have hterm : (fun j : Fin n ↦
      (if j = q then U₁ else 1) * pauliBasisOne (k j) * (if j = q then U₁ else 1)ᴴ) =
      fun j ↦ (if j = q then Complex.I ^ c.val else 1) • pauliBasisOne (Function.update k q r' j) :=
    funext fun j ↦ by rcases eq_or_ne j q with rfl | hj <;> simp [*]
  rw [hterm, piKronecker_smul, ← pauliBasis_def]; simp

private def pauliXBit : Fin 4 → ZMod 2 | 1 => 1 | 2 => 1 | _ => 0
private def pauliZBit : Fin 4 → ZMod 2 | 2 => 1 | 3 => 1 | _ => 0
private def pauliYFlag : Fin 4 → ℂ | 2 => Complex.I | _ => 1
private def pauliYPhase : Fin 4 → ZMod 4 | 2 => 1 | _ => 0
private def xzToPauli : ZMod 2 → ZMod 2 → Fin 4
  | 0, 0 => 0 | 1, 0 => 1 | 1, 1 => 2 | 0, 1 => 3
private def zmodSgn (b u : ZMod 2) : ℂ := if b = 1 ∧ u = 1 then -1 else 1
private lemma pauliBasisOne_eq_xz (r : Fin 4) (y x : ZMod 2) : pauliBasisOne r y x =
    if y = x + pauliXBit r then pauliYFlag r * zmodSgn (pauliZBit r) x else 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [pauliXBit, pauliYFlag, zmodSgn, pauliZBit, h11]
private lemma pauliXBit_xzToPauli (a b : ZMod 2) : pauliXBit (xzToPauli a b) = a := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> rfl
private lemma pauliZBit_xzToPauli (a b : ZMod 2) : pauliZBit (xzToPauli a b) = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> rfl
private lemma pauliYFlag_eq_pow (r : Fin 4) : pauliYFlag r = Complex.I ^ (pauliYPhase r).val := by
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
    simp [pauliYFlag, pauliYPhase, show (1 : ZMod 4).val = 1 from rfl]
private lemma zmodSgn_add_left (b₁ b₂ u : ZMod 2) :
    zmodSgn (b₁ + b₂) u = zmodSgn b₁ u * zmodSgn b₂ u := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> simp [zmodSgn, h11]
private lemma zmodSgn_add_right (b u₁ u₂ : ZMod 2) :
    zmodSgn b (u₁ + u₂) = zmodSgn b u₁ * zmodSgn b u₂ := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases u₁ with rfl | rfl <;>
    rcases zmod2_cases u₂ with rfl | rfl <;> simp [zmodSgn, h11]

private lemma cnotUnitary_conj_pauliBasis {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (k : Fin n → Fin 4) : ∃ (ph : ZMod 4) (k' : Fin n → Fin 4),
      cnotUnitary n c t * pauliBasis n k * (cnotUnitary n c t)ᴴ =
        (Complex.I ^ ph.val) • pauliBasis n k' := by
  let e := cnotBitAction n c t
  have he_inv : Function.Involutive e := cnotBitAction_involutive hct
  let k' : Fin n → Fin 4 := fun j ↦
    xzToPauli (if j = t then pauliXBit (k t) + pauliXBit (k c) else pauliXBit (k j))
      (if j = c then pauliZBit (k c) + pauliZBit (k t) else pauliZBit (k j))
  refine ⟨∑ j : Fin n, (pauliYPhase (k j) - pauliYPhase (k' j)), k', ?_⟩; ext y x
  have hconj : (cnotUnitary n c t * pauliBasis n k * (cnotUnitary n c t)ᴴ) y x =
      pauliBasis n k (e y) (e x) := by
    rw [(isHermitian_cnotUnitary hct).eq, Matrix.mul_apply, Finset.sum_eq_single (e x)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e y)]
      · simp [cnotUnitary_apply, e, he_inv y]
      · intro w _ hwy
        have hne : y ≠ cnotBitAction n c t w := fun h ↦ hwy (by rw [h]; exact (he_inv w).symm)
        simp [cnotUnitary_apply, hne]
      · intro hy; exact (hy (Finset.mem_univ (e y))).elim
    · intro z _ hzx; dsimp only [e] at hzx; simp [cnotUnitary_apply, hzx]
    · intro hx; exact (hx (Finset.mem_univ (e x))).elim
  rw [hconj, Matrix.smul_apply, smul_eq_mul, pauliBasis_apply, pauliBasis_apply]
  simp_rw [pauliBasisOne_eq_xz]
  have hcond : (∀ j : Fin n, e y j = e x j + pauliXBit (k j)) ↔
      (∀ j : Fin n, y j = x j + pauliXBit (k' j)) := by
    have h20 : (2 : ZMod 2) = 0 := rfl
    simp only [k', pauliXBit_xzToPauli]; refine ⟨fun hall j ↦ ?_, fun hall j ↦ ?_⟩
    · by_cases hjt : j = t
      · subst j; have ht := hall t; have hc := hall c
        simp only [e, cnotBitAction_self, cnotBitAction_ne hct] at ht hc
        simp only [↓reduceIte]; linear_combination ht - hc - pauliXBit (k c) * h20
      · have hj := hall j; simp only [e, cnotBitAction_ne hjt] at hj
        simp only [hjt, ↓reduceIte, hj]
    · by_cases hjt : j = t
      · subst j; have ht := hall t; have hc := hall c
        simp only [↓reduceIte] at ht; simp only [hct, ↓reduceIte] at hc
        simp only [e, cnotBitAction_self]; linear_combination ht + hc + pauliXBit (k c) * h20
      · have hj := hall j; simp only [hjt, ↓reduceIte] at hj
        simp only [e, cnotBitAction_ne hjt, hj]
  by_cases hyx : ∀ j : Fin n, y j = x j + pauliXBit (k' j)
  · have heyx := hcond.mpr hyx
    have hprod1 : (∏ j : Fin n, if e y j = e x j + pauliXBit (k j) then
        pauliYFlag (k j) * zmodSgn (pauliZBit (k j)) (e x j) else 0) =
        (∏ j : Fin n, pauliYFlag (k j)) * ∏ j : Fin n, zmodSgn (pauliZBit (k j)) (e x j) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left (heyx j)
    have hprod2 : (∏ j : Fin n, if y j = x j + pauliXBit (k' j) then
        pauliYFlag (k' j) * zmodSgn (pauliZBit (k' j)) (x j) else 0) =
        (∏ j : Fin n, pauliYFlag (k' j)) * ∏ j : Fin n, zmodSgn (pauliZBit (k' j)) (x j) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hyx j)
    have hsgn : (∏ j : Fin n, zmodSgn (pauliZBit (k j)) (e x j)) =
        ∏ j : Fin n, zmodSgn (pauliZBit (k' j)) (x j) := by
      let S : Finset (Fin n) := {c, t}
      rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S,
        Finset.prod_pair hct, Finset.prod_pair hct]
      have hct_eq : zmodSgn (pauliZBit (k c)) (e x c) * zmodSgn (pauliZBit (k t)) (e x t) =
          zmodSgn (pauliZBit (k' c)) (x c) * zmodSgn (pauliZBit (k' t)) (x t) := by
        simp only [e, cnotBitAction_ne hct, cnotBitAction_self, k', pauliZBit_xzToPauli,
          ↓reduceIte, hct.symm]
        rw [zmodSgn_add_right, zmodSgn_add_left]; ring
      congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjc : j ≠ c := fun h ↦ (Finset.mem_compl.mp hj) (by simp [S, h])
      have hjt : j ≠ t := fun h ↦ (Finset.mem_compl.mp hj) (by simp [S, h])
      simp [e, k', pauliZBit_xzToPauli, hjc, hjt]
    have hflags : (∏ j : Fin n, pauliYFlag (k j)) =
        Complex.I ^ (∑ j : Fin n, (pauliYPhase (k j) - pauliYPhase (k' j))).val *
          ∏ j : Fin n, pauliYFlag (k' j) := by
      simp_rw [pauliYFlag_eq_pow, complex_I_pow_prod_univ, ← complex_I_pow_zmod_add]
      congr 2; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_add_cancel _ _).symm
    rw [hprod1, hprod2, hsgn, hflags]; ring
  · have heyx : ¬∀ j : Fin n, e y j = e x j + pauliXBit (k j) := fun h ↦ hyx (hcond.mp h)
    push Not at heyx hyx; obtain ⟨j₁, hj₁⟩ := heyx; obtain ⟨j₂, hj₂⟩ := hyx
    rw [Finset.prod_eq_zero (Finset.mem_univ j₁) (ite_eq_right hj₁),
      Finset.prod_eq_zero (Finset.mem_univ j₂) (ite_eq_right hj₂), mul_zero]

private lemma unitary_conj_pauliBasis_perm_aux {n : ℕ}
    (W : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
    (hW : ∀ k : Fin n → Fin 4, ∃ (c : ZMod 4) (k' : Fin n → Fin 4),
      W.1 * pauliBasis n k * W.1ᴴ = (Complex.I ^ c.val) • pauliBasis n k') :
    ∃ σ : Equiv.Perm (Fin n → Fin 4),
      (∀ k, ∃ c : ZMod 4, W.1 * pauliBasis n k * W.1ᴴ = (Complex.I ^ c.val) • pauliBasis n (σ k)) ∧
      (∀ k', ∃ c : ZMod 4,
        W.1ᴴ * pauliBasis n k' * W.1 = (Complex.I ^ c.val) • pauliBasis n (σ.symm k')) := by
  let U := W.1
  let f : (Fin n → Fin 4) → Fin n → Fin 4 := fun k ↦ Classical.choose (Classical.choose_spec (hW k))
  have hf_spec (k : Fin n → Fin 4) : ∃ c : ZMod 4,
      U * pauliBasis n k * Uᴴ = (Complex.I ^ c.val) • pauliBasis n (f k) :=
    ⟨Classical.choose (hW k), Classical.choose_spec (Classical.choose_spec (hW k))⟩
  have hinv : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp W.2
  have hconj_inv (M : Matrix _ _ ℂ) : Uᴴ * (U * M * Uᴴ) * U = M := by
    calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hinv, Matrix.one_mul, Matrix.mul_one]
  have hinj : Function.Injective f := by
    intro k₁ k₂ hfk; obtain ⟨c₁, hk₁⟩ := hf_spec k₁; obtain ⟨c₂, hk₂⟩ := hf_spec k₂; rw [hfk] at hk₁
    have hpb : pauliBasis n k₁ = (Complex.I ^ (c₁ - c₂).val) • pauliBasis n k₂ := by
      calc pauliBasis n k₁ = Uᴴ * (U * pauliBasis n k₁ * Uᴴ) * U := (hconj_inv _).symm
        _ = (Complex.I ^ c₁.val) • (Uᴴ * pauliBasis n (f k₂) * U) := by
              rw [hk₁, Matrix.mul_smul, Matrix.smul_mul]
        _ = (Complex.I ^ (c₁ - c₂).val) •
              (Uᴴ * ((Complex.I ^ c₂.val) • pauliBasis n (f k₂)) * U) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← complex_I_pow_zmod_add,
                sub_add_cancel]
        _ = (Complex.I ^ (c₁ - c₂).val) • (Uᴴ * (U * pauliBasis n k₂ * Uᴴ) * U) := by rw [← hk₂]
        _ = (Complex.I ^ (c₁ - c₂).val) • pauliBasis n k₂ := by rw [hconj_inv]
    have htr := congrArg (fun M ↦ (pauliBasis n k₁ * M).trace) hpb
    simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliBasis_mul, smul_eq_mul,
      ↓reduceIte] at htr
    by_contra hne; rw [ite_eq_right hne, mul_zero] at htr
    exact (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)) htr
  let σ : Equiv.Perm (Fin n → Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, hf_spec, fun k' ↦ ?_⟩; obtain ⟨c, hk⟩ := hf_spec (σ.symm k')
  rw [show f (σ.symm k') = k' from σ.apply_symm_apply k'] at hk; refine ⟨-c, ?_⟩
  calc Uᴴ * pauliBasis n k' * U
      = (Complex.I ^ (-c).val) • (Uᴴ * ((Complex.I ^ c.val) • pauliBasis n k') * U) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← complex_I_pow_zmod_add,
            neg_add_cancel, ZMod.val_zero, pow_zero, one_smul]
    _ = (Complex.I ^ (-c).val) • (Uᴴ * (U * pauliBasis n (σ.symm k') * Uᴴ) * U) := by rw [← hk]
    _ = (Complex.I ^ (-c).val) • pauliBasis n (σ.symm k') := by rw [hconj_inv]

/-- Conjugating any `n`-qubit Pauli group element by a Clifford unitary stays in `pauliGroup n`. -/
theorem clifford_conj_mem_pauliGroup {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ} (hU : U ∈ cliffordGroup n)
    {P : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ} (hP : P ∈ pauliGroup n) :
    U * P * U⁻¹ ∈ pauliGroup n := by
  have hconj_of_basis : ∀ V : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ,
      (∀ k : Fin n → Fin 4, ∃ (c : ZMod 4) (k' : Fin n → Fin 4),
        V.1 * pauliBasis n k * V.1ᴴ = (Complex.I ^ c.val) • pauliBasis n k') →
      (∀ Q ∈ pauliGroup n, V * Q * V⁻¹ ∈ pauliGroup n) ∧
        (∀ Q ∈ pauliGroup n, V⁻¹ * Q * V ∈ pauliGroup n) := by
    intro V hV; obtain ⟨σ, hfwd, hbwd⟩ := unitary_conj_pauliBasis_perm_aux V hV
    refine ⟨fun Q hQ ↦ ?_, fun Q hQ ↦ ?_⟩
    · obtain ⟨ph, k, hQk⟩ := (mem_pauliGroup_iff n).mp hQ; obtain ⟨c, hc⟩ := hfwd k
      refine (mem_pauliGroup_iff n).mpr ⟨ph + c, σ k, ?_⟩; change V.1 * Q.1 * V.1ᴴ = _
      rw [hQk, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, ← complex_I_pow_zmod_add]
    · obtain ⟨ph, k', hQk⟩ := (mem_pauliGroup_iff n).mp hQ; obtain ⟨c, hc⟩ := hbwd k'
      refine (mem_pauliGroup_iff n).mpr ⟨ph + c, σ.symm k', ?_⟩; change V.1ᴴ * Q.1 * V.1 = _
      rw [hQk, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, ← complex_I_pow_zmod_add]
  have hgen_conj : ∀ V ∈ cliffordGenerators n,
      (∀ Q ∈ pauliGroup n, V * Q * V⁻¹ ∈ pauliGroup n) ∧
        (∀ Q ∈ pauliGroup n, V⁻¹ * Q * V ∈ pauliGroup n) := by
    rintro V (⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨c, t, hct, rfl⟩)
    · have hcoe : (hadamardUnitary n q).1 = Matrix.subsystemLift q hadamardGate := rfl
      exact hconj_of_basis _ fun k ↦ by
        rw [hcoe]; exact subsystemLift_conj_pauliBasis hadamardGate_conj_pauliBasisOne q k
    · have hcoe : (phaseSUnitary n q).1 = Matrix.subsystemLift q phaseSGate := rfl
      exact hconj_of_basis _ fun k ↦ by
        rw [hcoe]; exact subsystemLift_conj_pauliBasis phaseSGate_conj_pauliBasisOne q k
    · exact hconj_of_basis _ (cnotUnitary_conj_pauliBasis c t hct)
  have hind : ∀ W ∈ cliffordGroup n,
      (∀ Q ∈ pauliGroup n, W * Q * W⁻¹ ∈ pauliGroup n) ∧
        (∀ Q ∈ pauliGroup n, W⁻¹ * Q * W ∈ pauliGroup n) := by
    intro W hW; induction hW using Subgroup.closure_induction with
    | mem x hx => exact hgen_conj x hx
    | one => exact ⟨fun Q hQ ↦ by simpa using hQ, fun Q hQ ↦ by simpa using hQ⟩
    | mul x y _ _ ihx ihy =>
      exact ⟨fun Q hQ ↦ by rw [show x * y * Q * (x * y)⁻¹ = x * (y * Q * y⁻¹) * x⁻¹ by group]
                           exact ihx.1 _ (ihy.1 Q hQ),
        fun Q hQ ↦ by rw [show (x * y)⁻¹ * Q * (x * y) = y⁻¹ * (x⁻¹ * Q * x) * y by group]
                      exact ihy.2 _ (ihx.2 Q hQ)⟩
    | inv x _ ihx =>
      exact ⟨fun Q hQ ↦ by simpa using ihx.2 Q hQ, fun Q hQ ↦ by simpa using ihx.1 Q hQ⟩
  exact (hind U hU).1 P hP

/-- Conjugating `pauliBasis n k` by `U ∈ cliffordGroup n` yields `i^c • pauliBasis n k'`. -/
theorem clifford_conj_pauliBasis {n : ℕ} (U : cliffordGroup n) (k : Fin n → Fin 4) :
    ∃ (c : ZMod 4) (k' : Fin n → Fin 4),
      (U.1 : Matrix _ _ ℂ) * pauliBasis n k * (U.1 : Matrix _ _ ℂ)ᴴ =
        (Complex.I ^ c.val) • pauliBasis n k' := by
  obtain ⟨c, k', hk'⟩ :=
    (mem_pauliGroup_iff n).mp (clifford_conj_mem_pauliGroup U.2 (pauliBasis_mem_pauliGroup n k))
  exact ⟨c, k', by simpa [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose] using hk'⟩
/-- Permutation on `Fin n → Fin 4` induced by conjugating `pauliBasis n` by `U`. -/
noncomputable def cliffordPauliPerm {n : ℕ} (U : cliffordGroup n) : Equiv.Perm (Fin n → Fin 4) :=
  Classical.choose (unitary_conj_pauliBasis_perm_aux U.1 (clifford_conj_pauliBasis U))
/-- Every Clifford unitary fixes the identity index `0` under `cliffordPauliPerm`. -/
@[simp] theorem cliffordPauliPerm_zero {n : ℕ} (U : cliffordGroup n) :
    cliffordPauliPerm U 0 = 0 := by
  let W := U.1.1
  obtain ⟨c, hk⟩ :=
    (Classical.choose_spec (unitary_conj_pauliBasis_perm_aux U.1 (clifford_conj_pauliBasis U))).1 0
  have hk' : W * pauliBasis n 0 * Wᴴ =
      (Complex.I ^ c.val) • pauliBasis n (cliffordPauliPerm U 0) := hk
  have hunit : W * Wᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.1.2
  rw [pauliBasis_zero, Matrix.mul_one, hunit] at hk'; have htr := congrArg Matrix.trace hk'
  rw [Matrix.trace_one, Fintype.card_fun, ZMod.card, Fintype.card_fin, Matrix.trace_smul,
    trace_pauliBasis, smul_eq_mul] at htr
  by_contra hne; rw [ite_eq_right hne, mul_zero] at htr
  exact (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)) htr
@[simp] theorem cliffordPauliPerm_symm_zero {n : ℕ} (U : cliffordGroup n) :
    (cliffordPauliPerm U).symm 0 = 0 := by
  exact (cliffordPauliPerm U).symm_apply_eq.mpr (cliffordPauliPerm_zero U).symm
/-- Conjugating `E_k ρ E_kᴴ` by `U ∈ cliffordGroup n` permutes `pauliBasis` via `cliffordPauliPerm`
action. -/
theorem clifford_conj_pauliBasis_action {n : ℕ} (U : cliffordGroup n)
    (k : Fin n → Fin 4) (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (U.1 : Matrix _ _ ℂ) * (pauliBasis n k * ρ * (pauliBasis n k)ᴴ) * (U.1 : Matrix _ _ ℂ)ᴴ =
      pauliBasis n (cliffordPauliPerm U k) * ((U.1 : Matrix _ _ ℂ) * ρ * (U.1 : Matrix _ _ ℂ)ᴴ) *
        (pauliBasis n (cliffordPauliPerm U k))ᴴ := by
  let W := U.1.1
  obtain ⟨c, hk⟩ :=
    (Classical.choose_spec (unitary_conj_pauliBasis_perm_aux U.1 (clifford_conj_pauliBasis U))).1 k
  have hk' : W * pauliBasis n k * Wᴴ =
      (Complex.I ^ c.val) • pauliBasis n (cliffordPauliPerm U k) := hk
  have hunit : Wᴴ * W = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.1.2
  have hk_conj : W * (pauliBasis n k)ᴴ * Wᴴ =
      (Complex.I ^ (-c).val) • (pauliBasis n (cliffordPauliPerm U k))ᴴ := by
    have h := congrArg Matrix.conjTranspose hk'
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.conjTranspose_smul, star_complex_I_pow_zmod] at h; exact h
  have hphase : Complex.I ^ c.val * Complex.I ^ (-c).val = 1 := by
    rw [← complex_I_pow_zmod_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  change W * (pauliBasis n k * ρ * (pauliBasis n k)ᴴ) * Wᴴ =
    pauliBasis n (cliffordPauliPerm U k) * (W * ρ * Wᴴ) * (pauliBasis n (cliffordPauliPerm U k))ᴴ
  have hexp : W * (pauliBasis n k * ρ * (pauliBasis n k)ᴴ) * Wᴴ =
      (W * pauliBasis n k * Wᴴ) * (W * ρ * Wᴴ) * (W * (pauliBasis n k)ᴴ * Wᴴ) := by
    symm
    calc (W * pauliBasis n k * Wᴴ) * (W * ρ * Wᴴ) * (W * (pauliBasis n k)ᴴ * Wᴴ)
        = W * (pauliBasis n k * ((Wᴴ * W) * (ρ * ((Wᴴ * W) * (pauliBasis n k)ᴴ)))) * Wᴴ := by
            simp only [Matrix.mul_assoc]
      _ = W * (pauliBasis n k * ρ * (pauliBasis n k)ᴴ) * Wᴴ := by
            rw [hunit, Matrix.one_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hexp, hk', hk_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (Complex.I ^ (-c).val), hphase, one_smul]
end PauliAndClifford

/-! ### 3. Pauli Channels and Depolarizing Channels -/
section PauliChannels
/-- An `n`-qubit Pauli channel specified by a weight function `prob : (Fin n → Fin 4) → ℝ`. -/
@[ext] structure PauliChannel (n : ℕ) where
  /-- Probability assigned to each `n`-qubit Pauli basis operator `pauliBasis n k`. -/
  prob : (Fin n → Fin 4) → ℝ
/-- Validity predicate for an `n`-qubit Pauli channel (`0 ≤ P.prob k` and `∑ k, P.prob k = 1`). -/
def PauliChannel.IsValid {n : ℕ} (P : PauliChannel n) : Prop :=
  (∀ k, 0 ≤ P.prob k) ∧ ∑ k, P.prob k = 1
theorem PauliChannel.isValid_def {n : ℕ} (P : PauliChannel n) :
    P.IsValid ↔ (∀ k, 0 ≤ P.prob k) ∧ ∑ k, P.prob k = 1 := by rfl
@[simp, grind =] theorem PauliChannel.isValid_iff {n : ℕ} (P : PauliChannel n) :
    P.IsValid ↔ (∀ k, 0 ≤ P.prob k) ∧ ∑ k, P.prob k = 1 := by rfl
/-- Every probability in a valid Pauli channel is nonnegative. -/
theorem PauliChannel.prob_nonneg {n : ℕ} {P : PauliChannel n} (hP : P.IsValid)
    (k : Fin n → Fin 4) : 0 ≤ P.prob k := by exact hP.1 k
/-- Every probability in a valid Pauli channel is at most `1`. -/
theorem PauliChannel.prob_le_one {n : ℕ} {P : PauliChannel n} (hP : P.IsValid)
    (k : Fin n → Fin 4) : P.prob k ≤ 1 := by
  rw [← hP.2]; exact Finset.single_le_sum (fun j _ ↦ hP.1 j) (Finset.mem_univ k)
/-- Construct a single-qubit Pauli channel from `p : Fin 4 → ℝ` on `{I, X, Y, Z}`. -/
def PauliChannel.ofSingleQubit (p : Fin 4 → ℝ) : PauliChannel 1 where prob k := p (k 0)
@[simp] theorem PauliChannel.prob_ofSingleQubit (p : Fin 4 → ℝ) (k : Fin 1 → Fin 4) :
    (PauliChannel.ofSingleQubit p).prob k = p (k 0) := by rfl
/-- Convert an `n`-qubit Pauli channel into its Kraus channel with `M_k = √(P_k) E_k`. -/
noncomputable def PauliChannel.toKrausChannel {n : ℕ} (P : PauliChannel n) :
    KrausChannel (Fin n → ZMod 2) where
  kraus := (Finset.univ : Finset (Fin n → Fin 4)).toList.map
    fun k ↦ (Real.sqrt (P.prob k) : ℂ) • pauliBasis n k
@[simp] theorem PauliChannel.toKrausChannel_kraus {n : ℕ} (P : PauliChannel n) :
    P.toKrausChannel.kraus = (Finset.univ : Finset (Fin n → Fin 4)).toList.map
      fun k ↦ (Real.sqrt (P.prob k) : ℂ) • pauliBasis n k := by rfl
/-- The Kraus channel associated to a valid `n`-qubit Pauli channel is valid. -/
theorem PauliChannel.toKrausChannel_isValid {n : ℕ} {P : PauliChannel n} (hP : P.IsValid) :
    P.toKrausChannel.IsValid := by
  rw [KrausChannel.isValid_iff, PauliChannel.toKrausChannel_kraus, List.map_map, Function.comp_def]
  have hterm : (fun k : Fin n → Fin 4 ↦
      ((Real.sqrt (P.prob k) : ℂ) • pauliBasis n k)ᴴ *
        ((Real.sqrt (P.prob k) : ℂ) • pauliBasis n k)) =
      fun k ↦ (P.prob k : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := funext fun k ↦ by
    rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, pauliBasis_conjTranspose,
      pauliBasis_mul_self, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hP.1 k)]
  rw [hterm, Finset.sum_map_toList Finset.univ, ← Finset.sum_smul, ← Complex.ofReal_sum, hP.2,
    Complex.ofReal_one, one_smul]

/-- Direct action `E(ρ) = ∑ k, P_k E_k ρ E_kᴴ` of an `n`-qubit Pauli channel on `ρ`. -/
noncomputable def PauliChannel.apply {n : ℕ} (P : PauliChannel n)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  ∑ k : Fin n → Fin 4, (P.prob k : ℂ) • (pauliBasis n k * ρ * (pauliBasis n k)ᴴ)
theorem PauliChannel.apply_def {n : ℕ} (P : PauliChannel n)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    P.apply ρ = ∑ k : Fin n → Fin 4, (P.prob k : ℂ) • (pauliBasis n k * ρ * (pauliBasis n k)ᴴ) := by
  rfl
/-- For a valid `n`-qubit Pauli channel `P`, `P.toKrausChannel.apply ρ = P.apply ρ`. -/
theorem PauliChannel.toKrausChannel_apply {n : ℕ} {P : PauliChannel n} (hP : P.IsValid)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) : P.toKrausChannel.apply ρ = P.apply ρ := by
  rw [KrausChannel.apply_def, PauliChannel.toKrausChannel_kraus, List.map_map, Function.comp_def]
  have hterm : (fun k : Fin n → Fin 4 ↦
      ((Real.sqrt (P.prob k) : ℂ) • pauliBasis n k) * ρ *
        ((Real.sqrt (P.prob k) : ℂ) • pauliBasis n k)ᴴ) =
      fun k ↦ (P.prob k : ℂ) • (pauliBasis n k * ρ * (pauliBasis n k)ᴴ) := funext fun k ↦ by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hP.1 k)]
  rw [hterm, Finset.sum_map_toList Finset.univ, PauliChannel.apply_def]
/-- The Kraus linear map of a valid `n`-qubit Pauli channel is a quantum channel. -/
theorem PauliChannel.isQuantumChannel_toKrausChannel {n : ℕ} {P : PauliChannel n}
    (hP : P.IsValid) : QuantumInformation.IsQuantumChannel P.toKrausChannel.toLinearMap :=
  (P.toKrausChannel_isValid hP).isQuantumChannel

/-- Predicate characterizing a single-qubit depolarizing channel: `P(X) = P(Y) = P(Z)`. -/
def IsDepolarizingChannel (P : PauliChannel 1) : Prop :=
  P.prob (fun _ ↦ 1) = P.prob (fun _ ↦ 2) ∧ P.prob (fun _ ↦ 2) = P.prob (fun _ ↦ 3)
theorem isDepolarizingChannel_def (P : PauliChannel 1) :
    IsDepolarizingChannel P ↔
      P.prob (fun _ ↦ 1) = P.prob (fun _ ↦ 2) ∧ P.prob (fun _ ↦ 2) = P.prob (fun _ ↦ 3) := by rfl
@[simp, grind =] theorem isDepolarizingChannel_iff (P : PauliChannel 1) :
    IsDepolarizingChannel P ↔
      P.prob (fun _ ↦ 1) = P.prob (fun _ ↦ 2) ∧ P.prob (fun _ ↦ 2) = P.prob (fun _ ↦ 3) := by rfl

/-- Conjugate a Pauli channel by `U ∈ cliffordGroup n` along `cliffordPauliPerm U`. -/
noncomputable def PauliChannel.cliffordConj {n : ℕ} (U : cliffordGroup n)
    (P : PauliChannel n) : PauliChannel n where prob := P.prob ∘ (cliffordPauliPerm U).symm
@[simp] theorem PauliChannel.prob_cliffordConj {n : ℕ} (U : cliffordGroup n) (P : PauliChannel n)
    (k : Fin n → Fin 4) : (P.cliffordConj U).prob k = P.prob ((cliffordPauliPerm U).symm k) := by
  rfl
/-- Clifford conjugation preserves the identity weight `prob 0` of any Pauli channel. -/
theorem PauliChannel.prob_cliffordConj_zero {n : ℕ} (U : cliffordGroup n)
    (P : PauliChannel n) : (P.cliffordConj U).prob 0 = P.prob 0 := by simp
/-- Clifford conjugation preserves validity of a Pauli channel. -/
theorem PauliChannel.isValid_cliffordConj {n : ℕ} (U : cliffordGroup n)
    {P : PauliChannel n} (hP : P.IsValid) : (P.cliffordConj U).IsValid := by
  refine ⟨fun k ↦ hP.1 _, ?_⟩
  simpa using (Equiv.sum_comp (cliffordPauliPerm U).symm P.prob).trans hP.2
/-- Intertwining identity `U * P(ρ) * Uᴴ = (P.cliffordConj U)(U * ρ * Uᴴ)` for Clifford gates. -/
theorem PauliChannel.apply_cliffordConj {n : ℕ} (U : cliffordGroup n) (P : PauliChannel n)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (U.1 : Matrix _ _ ℂ) * P.apply ρ * (U.1 : Matrix _ _ ℂ)ᴴ =
      (P.cliffordConj U).apply ((U.1 : Matrix _ _ ℂ) * ρ * (U.1 : Matrix _ _ ℂ)ᴴ) := by
  rw [PauliChannel.apply_def, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, clifford_conj_pauliBasis_action]
  rw [PauliChannel.apply_def]; conv_rhs => rw [← Equiv.sum_comp (cliffordPauliPerm U)]
  simp
/-- Kraus-channel intertwining identity for pushing a valid Pauli channel `P` past `U`. -/
theorem PauliChannel.toKrausChannel_cliffordConj_apply {n : ℕ} (U : cliffordGroup n)
    {P : PauliChannel n} (hP : P.IsValid) (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    ((KrausChannel.ofUnitary (U.1 : Matrix _ _ ℂ)).comp P.toKrausChannel).apply ρ =
      (((P.cliffordConj U).toKrausChannel).comp
        (KrausChannel.ofUnitary (U.1 : Matrix _ _ ℂ))).apply ρ := by
  rw [KrausChannel.apply_comp, KrausChannel.apply_ofUnitary, P.toKrausChannel_apply hP,
    P.apply_cliffordConj U ρ, KrausChannel.apply_comp, KrausChannel.apply_ofUnitary,
    (P.cliffordConj U).toKrausChannel_apply (P.isValid_cliffordConj U hP)]

end PauliChannels

end Papers.arxiv_2405_19891
