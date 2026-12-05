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

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.UnitaryDesign.SecondMomentExt
public import Papers.arxiv_2405_19891.PauliCliffordChannels
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Data.Matrix.PEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Superoperator Representation, Quantum Fidelities, and Horodecki–Nielsen Formula

Formalization in Lean 4 under standard Lean axioms of Roth's column-vectorization lemma, the
superoperator representation of Kraus and Pauli channels, superoperator trace and composition
identities, Uhlmann state fidelity (via `Matrix.schattenNorm` in
`PaperLib.Analysis.Matrix.SchattenNorm`), gate fidelity, process fidelity, Haar-averaged gate
fidelity, and the Horodecki–Nielsen average gate fidelity formula (via
`Matrix.integral_unitaryGroup_normSq_trace_conj_mul` in
`PaperLib.InformationTheory.UnitaryDesign.SecondMomentExt`).

## Main declarations

- `vec_mul_mul_eq_kronecker_mulVec`, `superoperator`, `vec_apply_eq_superoperator_mulVec`,
  `superoperator_unique`, `superoperator_ofUnitary`, `superoperator_eq_sum`,
  `trace_superoperator_eq_ofReal_re`, `trace_superoperator_re_nonneg`,
  `superoperator_pauliChannel`, `trace_superoperator_pauliChannel`,
  `trace_superoperator_pauliBasis`, `superoperator_comp`, `trace_superoperator_tensor`,
  `trace_superoperator_unitary_conj`.
- `pureState`, `stateFidelity`, `stateFidelity_eq_sq_re_trace_sqrt`, `stateFidelity_nonneg`,
  `stateFidelity_comm`, `isDensityMatrix_stateFidelity_le_one`, `stateFidelity_pureState`,
  `gateFidelity`, `gateFidelity_pureState`, `avgGateFidelity`, `gateErrorRate`,
  `avgGateFidelity_eq_one`, `processFidelity`, `processFidelity_eq_trace_superoperator`,
  `avgGateFidelity_one_eq_horodecki_nielsen`, `avgGateFidelity_eq_trace_superoperator`,
  `gateErrorRate_eq_trace_superoperator`.

## Source correspondence

Corresponds to `scripts/2-newprelim.tex` (Section 2.4) and
`scripts/8-0-proof.tex` (Appendix A `T3`):
`def:vectorization`, `lem:roth`, `def:superoperator`, `lem: superoperator unitary`,
`lem: superoperator not unitary`, `cor:sup multiqubit`, `rmk:trace`, `lem:trace composition`,
`lem:trace tensor`, `eqn: state fidelity`, `eqn: gate fidelity`, `eqn: reduced gate fidelity`,
`eqn: average gate fidelity original`, `eqn: gate error`, `lem: simplified`,
`lem: process fidelity with super operator`, `eqn: average gate fidelity`,
`eqn: average fidelity simplified`, `eqn:trace and epsilon`.
-/

public section

open MeasureTheory
open scoped ComplexOrder Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_19891

/-! ### Private List, Matrix, and Integral Helpers -/

section Helpers

private lemma list_sum_map_add {α M : Type*} [AddCommMonoid M] (l : List α) (f g : α → M) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; abel
private lemma list_sum_map_mul_left {α R : Type*} [NonUnitalNonAssocSemiring R]
    (a : R) (l : List α) (f : α → R) :
    (l.map fun x ↦ a * f x).sum = a * (l.map f).sum := by
  induction l with | nil => simp | cons x t ih => simp [List.map_cons, List.sum_cons, ih, mul_add]
private lemma list_sum_map_mul_right {α R : Type*} [NonUnitalNonAssocSemiring R]
    (l : List α) (f : α → R) (b : R) :
    (l.map fun x ↦ f x * b).sum = (l.map f).sum * b := by
  induction l with | nil => simp | cons x t ih => simp [List.map_cons, List.sum_cons, ih, add_mul]
private lemma list_sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (l₁ : List α) (l₂ : α → List β) (f : β → M) :
    ((l₁.flatMap l₂).map f).sum = (l₁.map fun a ↦ ((l₂ a).map f).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
private lemma trace_list_sum {m R : Type*} [Fintype m] [AddCommMonoid R]
    (l : List (Matrix m m R)) : l.sum.trace = (l.map Matrix.trace).sum := by
  induction l with | nil => simp | cons a t ih => simp [List.map_cons, List.sum_cons, ih]
private lemma vec_list_sum {m n R : Type*} [AddCommMonoid R] (l : List (Matrix m n R)) :
    l.sum.vec = (l.map Matrix.vec).sum := by
  induction l with | nil => simp | cons a t ih => simp [List.map_cons, List.sum_cons, ih]
private lemma list_sum_mulVec {m n R : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    (l : List (Matrix m n R)) (v : n → R) : l.sum *ᵥ v = (l.map fun M ↦ M *ᵥ v).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.sum_cons, ih, Matrix.add_mulVec]
private lemma dotProduct_list_sum {m R : Type*} [Fintype m] [NonUnitalNonAssocSemiring R]
    (u : m → R) (l : List (m → R)) : u ⬝ᵥ l.sum = (l.map fun v ↦ u ⬝ᵥ v).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.sum_cons, ih, dotProduct_add]
private lemma conjTranspose_transpose_eq_map_star {m n R : Type*} [Star R] (A : Matrix m n R) :
    (Aᴴ)ᵀ = A.map star := rfl
private lemma map_star_kronecker {l m n p R : Type*} [CommMonoid R] [StarMul R]
    (A : Matrix l m R) (B : Matrix n p R) : (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [star_mul']
private lemma trace_map_star {m R : Type*} [Fintype m] [AddCommMonoid R] [StarAddMonoid R]
    (A : Matrix m m R) : (A.map star).trace = star A.trace := by simp [Matrix.trace, star_sum]

end Helpers

/-! ### 1. Vectorization, Roth's Lemma, Superoperators, and Trace Identities -/

section Superoperators

/-- **Roth's lemma**: column vectorization satisfies `(A * B * C).vec = (Cᵀ ⊗ₖ A) *ᵥ B.vec`. -/
theorem vec_mul_mul_eq_kronecker_mulVec {l m n p R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (A : Matrix l m R) (B : Matrix m n R) (C : Matrix n p R) :
    (A * B * C).vec = (Cᵀ ⊗ₖ A) *ᵥ B.vec := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Superoperator matrix representation `S_E : Matrix (d × d) (d × d) ℂ` of a Kraus channel `E`. -/
def superoperator {d : Type*} [Fintype d] [DecidableEq d] (E : KrausChannel d) :
    Matrix (d × d) (d × d) ℂ :=
  Matrix.of fun p q : d × d ↦ (E.apply (Matrix.single q.2 q.1 1)) p.2 p.1

/-- Definitional expansion of `superoperator`. -/
theorem superoperator_def {d : Type*} [Fintype d] [DecidableEq d] (E : KrausChannel d) :
    superoperator E =
      Matrix.of fun p q : d × d ↦ (E.apply (Matrix.single q.2 q.1 1)) p.2 p.1 := by rfl

/-- Two Kraus channels with identical matrix actions have equal superoperators. -/
theorem superoperator_congr {d : Type*} [Fintype d] [DecidableEq d]
    {E₁ E₂ : KrausChannel d} (h : ∀ ρ : Matrix d d ℂ, E₁.apply ρ = E₂.apply ρ) :
    superoperator E₁ = superoperator E₂ := by
  ext p q; simp only [superoperator_def, Matrix.of_apply, h]

private lemma matrix_eq_sum_single {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    (ρ : Matrix d d R) : ρ = ∑ q : d × d, ρ q.2 q.1 • Matrix.single q.2 q.1 1 := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (j, i)]
  · simp
  · intro q _ hq
    have hnot : ¬(q.2 = i ∧ q.1 = j) := fun ⟨h2, h1⟩ ↦ hq (Prod.ext h1 h2)
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ (j, i))).elim

private lemma apply_sum {ι d : Type*} [Fintype d] (s : Finset ι)
    (E : KrausChannel d) (f : ι → Matrix d d ℂ) :
    E.apply (∑ x ∈ s, f x) = ∑ x ∈ s, E.apply (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, E.apply_add, ih]

/-- Defining vectorization identity: `(E.apply ρ).vec = superoperator E *ᵥ ρ.vec`. -/
theorem vec_apply_eq_superoperator_mulVec {d : Type*} [Fintype d] [DecidableEq d]
    (E : KrausChannel d) (ρ : Matrix d d ℂ) :
    (E.apply ρ).vec = superoperator E *ᵥ ρ.vec := by
  conv_lhs => rw [matrix_eq_sum_single ρ, apply_sum, Matrix.vec_sum]
  ext p
  simp only [Finset.sum_apply, E.apply_smul, Matrix.vec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, superoperator_def, Matrix.of_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change ρ q.2 q.1 * (E.apply (Matrix.single q.2 q.1 1)) p.2 p.1 = _
  exact mul_comm _ _

/-- Uniqueness of the superoperator matrix characterized by `(E.apply ρ).vec = S *ᵥ ρ.vec`. -/
theorem superoperator_unique {d : Type*} [Fintype d] [DecidableEq d]
    (E : KrausChannel d) {S : Matrix (d × d) (d × d) ℂ}
    (hS : ∀ ρ : Matrix d d ℂ, (E.apply ρ).vec = S *ᵥ ρ.vec) : S = superoperator E := by
  ext p q
  have h1 := congrFun ((hS (Matrix.single q.2 q.1 1)).symm.trans
    (vec_apply_eq_superoperator_mulVec E (Matrix.single q.2 q.1 1))) p
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Finset.sum_eq_single q, Finset.sum_eq_single q] at h1
  · change S p q * (Matrix.single q.2 q.1 (1 : ℂ)) q.2 q.1 =
      superoperator E p q * (Matrix.single q.2 q.1 (1 : ℂ)) q.2 q.1 at h1
    simpa using h1
  · intro r _ hrq
    have hnot : ¬(q.2 = r.2 ∧ q.1 = r.1) := fun ⟨h2, h1'⟩ ↦ hrq (Prod.ext h1'.symm h2.symm)
    change superoperator E p r * (Matrix.single q.2 q.1 (1 : ℂ)) r.2 r.1 = 0
    simp [hnot]
  · intro hq; exact (hq (Finset.mem_univ q)).elim
  · intro r _ hrq
    have hnot : ¬(q.2 = r.2 ∧ q.1 = r.1) := fun ⟨h2, h1'⟩ ↦ hrq (Prod.ext h1'.symm h2.symm)
    change S p r * (Matrix.single q.2 q.1 (1 : ℂ)) r.2 r.1 = 0
    simp [hnot]
  · intro hq; exact (hq (Finset.mem_univ q)).elim

/-- Superoperator of the identity channel is `1`. -/
@[simp] theorem superoperator_id (d : Type*) [Fintype d] [DecidableEq d] :
    superoperator (KrausChannel.id d) = 1 := by
  symm; exact superoperator_unique _ fun ρ ↦ by simp

/-- Superoperator of a unitary channel: `superoperator (ofUnitary U) = U.map star ⊗ₖ U`. -/
theorem superoperator_ofUnitary {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix d d ℂ) :
    superoperator (KrausChannel.ofUnitary U) = U.map star ⊗ₖ U := by
  symm; refine superoperator_unique _ fun ρ ↦ ?_
  rw [KrausChannel.apply_ofUnitary, vec_mul_mul_eq_kronecker_mulVec,
    conjTranspose_transpose_eq_map_star]

/-- Superoperator of a general Kraus channel: `superoperator E = ∑_k M_k.map star ⊗ₖ M_k`. -/
theorem superoperator_eq_sum {d : Type*} [Fintype d] [DecidableEq d] (E : KrausChannel d) :
    superoperator E = (E.kraus.map fun M ↦ M.map star ⊗ₖ M).sum := by
  symm; refine superoperator_unique E fun ρ ↦ ?_
  rw [KrausChannel.apply_def, vec_list_sum, list_sum_mulVec, List.map_map, List.map_map]
  congr 1; exact List.map_congr_left fun M _ ↦ vec_mul_mul_eq_kronecker_mulVec M ρ Mᴴ

private lemma trace_superoperator_eq_sum_normSq {d : Type*} [Fintype d] [DecidableEq d]
    (E : KrausChannel d) :
    (superoperator E).trace = (((E.kraus.map fun M ↦ Complex.normSq M.trace).sum : ℝ) : ℂ) := by
  rw [superoperator_eq_sum, trace_list_sum, List.map_map, Function.comp_def]
  have hterm : (fun M : Matrix d d ℂ ↦ (M.map star ⊗ₖ M).trace) =
      fun M : Matrix d d ℂ ↦ (Complex.normSq M.trace : ℂ) := funext fun M ↦ by
    rw [Matrix.trace_kronecker, trace_map_star, mul_comm, Complex.star_def, Complex.mul_conj]
  rw [hterm]; induction E.kraus with
  | nil => simp
  | cons M t ih => simp [List.map_cons, List.sum_cons, ih]

/-- The trace of any Kraus channel's superoperator is real. -/
theorem trace_superoperator_eq_ofReal_re {d : Type*} [Fintype d] [DecidableEq d]
    (E : KrausChannel d) : (superoperator E).trace = ((superoperator E).trace.re : ℂ) := by
  rw [trace_superoperator_eq_sum_normSq, Complex.ofReal_re]

/-- The real part of the trace of any Kraus channel's superoperator is nonnegative. -/
theorem trace_superoperator_re_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (E : KrausChannel d) : 0 ≤ (superoperator E).trace.re := by
  rw [trace_superoperator_eq_sum_normSq, Complex.ofReal_re]; refine List.sum_nonneg ?_
  intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨M, _, rfl⟩; exact Complex.normSq_nonneg _

/-- Superoperator of a valid `n`-qubit Pauli channel as a convex combination of Pauli unitaries. -/
theorem superoperator_pauliChannel {n : ℕ} {P : PauliChannel n} (hP : P.IsValid) :
    superoperator P.toKrausChannel =
      ∑ k : Fin n → Fin 4,
        (P.prob k : ℂ) • superoperator (KrausChannel.ofUnitary (pauliBasis n k)) := by
  rw [superoperator_eq_sum, PauliChannel.toKrausChannel_kraus, List.map_map, Function.comp_def]
  have hterm : (fun k : Fin n → Fin 4 ↦
      ((Real.sqrt (P.prob k) : ℂ) • pauliBasis n k).map star ⊗ₖ
        ((Real.sqrt (P.prob k) : ℂ) • pauliBasis n k)) =
      fun k : Fin n → Fin 4 ↦
        (P.prob k : ℂ) • superoperator (KrausChannel.ofUnitary (pauliBasis n k)) :=
    funext fun k ↦ by
    have hmap : ((Real.sqrt (P.prob k) : ℂ) • pauliBasis n k).map star =
        (Real.sqrt (P.prob k) : ℂ) • (pauliBasis n k).map star := by ext i j; simp
    rw [hmap, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (P.prob_nonneg hP k), superoperator_ofUnitary]
  rw [hterm, Finset.sum_map_toList Finset.univ]

/-- Trace of the superoperator of an `n`-qubit Pauli basis operator `pauliBasis n k`. -/
theorem trace_superoperator_pauliBasis (n : ℕ) (k : Fin n → Fin 4) :
    (superoperator (KrausChannel.ofUnitary (pauliBasis n k))).trace =
      if k = 0 then ((2 ^ n : ℕ) : ℂ) ^ 2 else 0 := by
  rw [superoperator_ofUnitary, Matrix.trace_kronecker, trace_map_star, trace_pauliBasis]
  split_ifs with hk
  · simp [sq]
  · simp

/-- Trace of the superoperator of `pauliBasis n 0` is `(2^n)^2`. -/
theorem trace_superoperator_pauliBasis_zero (n : ℕ) :
    (superoperator (KrausChannel.ofUnitary (pauliBasis n 0))).trace = ((2 ^ n : ℕ) : ℂ) ^ 2 := by
  rw [trace_superoperator_pauliBasis]; simp

/-- Trace of the superoperator of any non-identity `pauliBasis n k` (`k ≠ 0`) is `0`. -/
theorem trace_superoperator_pauliBasis_ne_zero (n : ℕ) {k : Fin n → Fin 4} (hk : k ≠ 0) :
    (superoperator (KrausChannel.ofUnitary (pauliBasis n k))).trace = 0 := by
  simp [trace_superoperator_pauliBasis, hk]

/-- Complex superoperator trace of a valid `n`-qubit Pauli channel: `Tr[S_P] = (2^n)^2 * P_0`. -/
theorem trace_superoperator_pauliChannel {n : ℕ} {P : PauliChannel n} (hP : P.IsValid) :
    (superoperator P.toKrausChannel).trace = ((2 ^ n : ℕ) ^ 2 : ℂ) * (P.prob 0 : ℂ) := by
  rw [superoperator_pauliChannel hP, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_superoperator_pauliBasis, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · push_cast; simp [mul_comm]
  · intro k _ hk0; simp [hk0]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

/-- Real superoperator trace of a valid `n`-qubit Pauli channel: `Re Tr[S_P] = (2^n)^2 * P_0`. -/
theorem trace_superoperator_pauliChannel_re {n : ℕ} {P : PauliChannel n} (hP : P.IsValid) :
    (superoperator P.toKrausChannel).trace.re = ((2 ^ n : ℕ) ^ 2 : ℝ) * P.prob 0 := by
  have h : (((2 ^ n : ℕ) ^ 2 : ℂ) * (P.prob 0 : ℂ)) =
      ((((2 ^ n : ℕ) ^ 2 : ℝ) * P.prob 0 : ℝ) : ℂ) := by push_cast; rfl
  rw [trace_superoperator_pauliChannel hP, h, Complex.ofReal_re]

/-- Multiplicativity of superoperators under sequential composition. -/
theorem superoperator_comp {d : Type*} [Fintype d] [DecidableEq d] (E₁ E₀ : KrausChannel d) :
    superoperator (E₁.comp E₀) = superoperator E₁ * superoperator E₀ := by
  symm; refine superoperator_unique (E₁.comp E₀) fun ρ ↦ ?_
  rw [KrausChannel.apply_comp, vec_apply_eq_superoperator_mulVec,
    vec_apply_eq_superoperator_mulVec, Matrix.mulVec_mulVec]

/-- Multiplicativity of superoperator traces under parallel tensor product. -/
theorem trace_superoperator_tensor {d₀ d₁ : Type*} [Fintype d₀] [DecidableEq d₀]
    [Fintype d₁] [DecidableEq d₁] (E₀ : KrausChannel d₀) (E₁ : KrausChannel d₁) :
    (superoperator (E₀.tensor E₁)).trace = (superoperator E₀).trace * (superoperator E₁).trace := by
  rw [superoperator_eq_sum, KrausChannel.kraus_tensor, list_sum_map_flatMap, trace_list_sum]
  simp only [List.map_map, Function.comp_def, trace_list_sum, map_star_kronecker,
    Matrix.trace_kronecker]
  have hterm : (E₀.kraus.map fun M ↦
      (E₁.kraus.map fun N ↦
        (M.map star).trace * (N.map star).trace * (M.trace * N.trace)).sum).sum =
      (E₀.kraus.map fun M ↦ ((M.map star).trace * M.trace) *
        (E₁.kraus.map fun N ↦ (N.map star).trace * N.trace).sum).sum := by
    congr 1; refine List.map_congr_left fun M _ ↦ ?_
    rw [← list_sum_map_mul_left]; congr 1; exact List.map_congr_left fun N _ ↦ by ring
  rw [hterm, list_sum_map_mul_right E₀.kraus (fun M ↦ (M.map star).trace * M.trace)
      ((E₁.kraus.map fun N ↦ (N.map star).trace * N.trace).sum),
    superoperator_eq_sum, superoperator_eq_sum, trace_list_sum, trace_list_sum]
  simp [List.map_map, Function.comp_def, Matrix.trace_kronecker]

/-- Left-canceling `ofUnitary Uᴴ` against `ofUnitary U` at the superoperator level. -/
theorem superoperator_ofUnitary_conjTranspose_comp {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : KrausChannel d) :
    superoperator ((KrausChannel.ofUnitary Uᴴ).comp ((KrausChannel.ofUnitary U).comp E)) =
      superoperator E := by
  refine superoperator_congr fun ρ ↦ ?_
  have hunit : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [KrausChannel.apply_comp, KrausChannel.apply_ofUnitary,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hunit, Matrix.one_mul, Matrix.mul_one]

/-- Trace of a superoperator is invariant under conjugation by a unitary channel `ofUnitary U`. -/
theorem trace_superoperator_unitary_conj {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : KrausChannel d) :
    (superoperator
      ((KrausChannel.ofUnitary U).comp (E.comp (KrausChannel.ofUnitary Uᴴ)))).trace =
      (superoperator E).trace := by
  have hcomp : superoperator ((KrausChannel.ofUnitary Uᴴ).comp (KrausChannel.ofUnitary U)) = 1 := by
    refine (superoperator_congr fun ρ ↦ ?_).trans (superoperator_id d)
    have hunit : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
    simp only [KrausChannel.apply_comp, KrausChannel.apply_ofUnitary, KrausChannel.apply_id,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hunit, Matrix.one_mul, Matrix.mul_one]
  rw [superoperator_comp, superoperator_comp, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← superoperator_comp, hcomp, Matrix.mul_one]

/-- Trace of a superoperator is invariant under conjugation by `ofUnitary Uᴴ` for unitary `U`. -/
theorem trace_superoperator_conjTranspose_conj {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : KrausChannel d) :
    (superoperator
      ((KrausChannel.ofUnitary Uᴴ).comp (E.comp (KrausChannel.ofUnitary U)))).trace =
      (superoperator E).trace := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup d ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  simpa using trace_superoperator_unitary_conj hU' E

end Superoperators

/-! ### 2. State Fidelity, Gate Fidelity, Process Fidelity, and Average Gate Fidelity -/

section Fidelities

/-- Rank-one outer product `|ψ⟩⟨ψ| = vecMulVec ψ (star ψ)` of a vector `ψ : d → ℂ`. -/
def pureState {d : Type*} (ψ : d → ℂ) : Matrix d d ℂ := Matrix.vecMulVec ψ (star ψ)

/-- Entrywise evaluation of `pureState ψ`. -/
@[simp, grind =] theorem pureState_apply {d : Type*} (ψ : d → ℂ) (i j : d) :
    pureState ψ i j = ψ i * star (ψ j) := by rfl

/-- `pureState ψ` is Hermitian for every `ψ : d → ℂ`. -/
theorem isHermitian_pureState {d : Type*} (ψ : d → ℂ) : (pureState ψ).IsHermitian := by
  ext i j; simp [mul_comm]

/-- `pureState ψ` is positive semidefinite for every `ψ : d → ℂ`. -/
theorem posSemidef_pureState {d : Type*} (ψ : d → ℂ) : (pureState ψ).PosSemidef := by
  refine ⟨isHermitian_pureState ψ, fun x ↦ ?_⟩
  let s : ℂ := x.sum fun i xi ↦ star xi * ψ i
  have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * pureState ψ i j * xj) =
      s * star s := by
    dsimp only [s]
    simp only [Finsupp.sum, pureState_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, Complex.star_def, Complex.mul_conj]
  exact Complex.nonneg_iff.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩

/-- Matrix trace of `pureState ψ` equals `star ψ ⬝ᵥ ψ`. -/
@[simp] theorem trace_pureState {d : Type*} [Fintype d] (ψ : d → ℂ) :
    (pureState ψ).trace = star ψ ⬝ᵥ ψ := by simp [Matrix.trace, dotProduct, mul_comm]

private lemma sum_norm_sq_eq_one_of_star_dotProduct {d : Type*} [Fintype d] {ψ : d → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : ∑ i : d, ‖ψ i‖ ^ 2 = 1 := by
  have hterm : ∀ i : d, ‖ψ i‖ ^ 2 = (star (ψ i) * ψ i).re := fun i ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (ψ i)),
      ← Complex.mul_conj, ← Complex.star_def, mul_comm]
  simp_rw [hterm, ← Complex.re_sum]
  change (star ψ ⬝ᵥ ψ).re = 1
  rw [hψ, Complex.one_re]

/-- For a normalized state vector `ψ : d → ℂ` (`star ψ ⬝ᵥ ψ = 1`), `pureState ψ` is a density
matrix. -/
theorem isDensityMatrix_pureState {d : Type*} [Fintype d] {ψ : d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (pureState ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_pureState ψ, by rw [trace_pureState, hψ]⟩

private lemma pureState_mul_pureState {d : Type*} [Fintype d] (ψ φ : d → ℂ) :
    pureState ψ * pureState φ = (star ψ ⬝ᵥ φ) • Matrix.vecMulVec ψ (star φ) := by
  ext i j; simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
private lemma mul_pureState_conjTranspose {d : Type*} [Fintype d]
    (A B : Matrix d d ℂ) (ψ : d → ℂ) :
    A * pureState ψ * Bᴴ = Matrix.vecMulVec (A *ᵥ ψ) (star (B *ᵥ ψ)) := by
  ext i j; simp only [Matrix.mul_apply, pureState_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
private lemma pureState_mul_matrix_mul_pureState {d : Type*} [Fintype d]
    (φ : d → ℂ) (A : Matrix d d ℂ) :
    pureState φ * A * pureState φ = (star φ ⬝ᵥ (A *ᵥ φ)) • pureState φ := by
  ext i j; simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_norm_toEuclideanLin_sq_eq_re_trace {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) (M : Matrix d d ℂ) :
    ∑ i : ι, ‖M.toEuclideanLin (b i)‖ ^ 2 = (Mᴴ * M).trace.re := by
  let row : d → EuclideanSpace ℂ d := fun k ↦
    (WithLp.equiv 2 (d → ℂ)).symm fun j ↦ star (M k j)
  have hinner : ∀ (i : ι) (k : d),
      inner ℂ (row k) (b i) = (M.toEuclideanLin (b i)).ofLp k := fun i k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← Matrix.toEuclideanCLM_apply]
    change (b i).ofLp ⬝ᵥ star (row k).ofLp = (Matrix.toEuclideanCLM (𝕜 := ℂ) M (b i)) k
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp only [row, dotProduct, Pi.star_apply, WithLp.equiv_symm_apply, star_star]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hnorm_sq : ∀ i : ι, ‖M.toEuclideanLin (b i)‖ ^ 2 =
      ∑ k : d, ‖inner ℂ (b i) (row k)‖ ^ 2 := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hinner i k, norm_inner_symm]
  simp_rw [hnorm_sq]
  rw [Finset.sum_comm]
  simp_rw [b.sum_sq_norm_inner_right]
  have hrow : ∀ k : d, ‖row k‖ ^ 2 = ∑ j : d, (star (M k j) * M k j).re := fun k ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖star (M k j)‖ ^ 2 = (star (M k j) * M k j).re
    rw [norm_star, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (M k j)),
      ← Complex.mul_conj, ← Complex.star_def, mul_comm]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]

private lemma schattenNorm_one_mul_le_schattenNorm_two {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    Matrix.schattenNorm 1 (A * B) ≤ Matrix.schattenNorm 2 A * Matrix.schattenNorm 2 B := by
  let T : EuclideanSpace ℂ d →ₗ[ℂ] EuclideanSpace ℂ d := (A * B).toEuclideanLin
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ d) = Fintype.card d := finrank_euclideanSpace
  let e : OrthonormalBasis (Fin (Module.finrank ℂ (EuclideanSpace ℂ d))) ℂ (EuclideanSpace ℂ d) :=
    T.rightSingularBasis
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hsv_eq : ∀ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ d)),
      inner ℂ (w i) (T (e i)) = (T.singularValues i : ℂ) := fun i ↦ by
    by_cases h0 : T.singularValues i = 0
    · have hTe : T (e i) = 0 := T.apply_rightSingularBasis_eq_zero_iff.mpr h0
      simp [hTe, h0]
    · rw [hw i i rfl h0, T.apply_rightSingularBasis i, inner_smul_right,
        T.inner_leftSingularVector i i]
      simp [h0]
  have hT_comp : ∀ x : EuclideanSpace ℂ d,
      T x = A.toEuclideanLin (B.toEuclideanLin x) := fun x ↦ by
    dsimp only [T]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (EuclideanSpace.basisFun d ℂ).toBasis
        (EuclideanSpace.basisFun d ℂ).toBasis (EuclideanSpace.basisFun d ℂ).toBasis A B]
    rfl
  have hadj : ∀ x y : EuclideanSpace ℂ d,
      inner ℂ x (A.toEuclideanLin y) = inner ℂ (Aᴴ.toEuclideanLin x) y := fun x y ↦ by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint A,
      LinearMap.adjoint_inner_left A.toEuclideanLin y x]
  have hterm : ∀ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ d)),
      T.singularValues i ≤ ‖Aᴴ.toEuclideanLin (w i)‖ * ‖B.toEuclideanLin (e i)‖ := fun i ↦ by
    have hnn : 0 ≤ T.singularValues i := T.singularValues_nonneg i
    have h1 : T.singularValues i = ‖inner ℂ (w i) (T (e i))‖ := by
      rw [hsv_eq i, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [h1, hT_comp (e i), hadj (w i) (B.toEuclideanLin (e i))]
    exact norm_inner_le_norm _ _
  have hsum_eq : Matrix.schattenNorm 1 (A * B) =
      ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ d)), T.singularValues i := by
    rw [Matrix.schattenNorm_one]
    exact Fintype.sum_equiv (Fin.castOrderIso hcard.symm).toEquiv _ _ fun i ↦ rfl
  have hcs : ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ d)),
      ‖Aᴴ.toEuclideanLin (w i)‖ * ‖B.toEuclideanLin (e i)‖ ≤
      Real.sqrt (∑ i, ‖Aᴴ.toEuclideanLin (w i)‖ ^ 2) *
        Real.sqrt (∑ i, ‖B.toEuclideanLin (e i)‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hA : ∑ i, ‖Aᴴ.toEuclideanLin (w i)‖ ^ 2 = Matrix.schattenNorm 2 A ^ 2 := by
    rw [sum_norm_toEuclideanLin_sq_eq_re_trace w Aᴴ, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm A Aᴴ, Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
      RCLike.re_to_complex]
  have hB : ∑ i, ‖B.toEuclideanLin (e i)‖ ^ 2 = Matrix.schattenNorm 2 B ^ 2 := by
    rw [sum_norm_toEuclideanLin_sq_eq_re_trace e B,
      Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, RCLike.re_to_complex]
  calc Matrix.schattenNorm 1 (A * B)
      = ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ d)), T.singularValues i := hsum_eq
    _ ≤ ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ d)),
          ‖Aᴴ.toEuclideanLin (w i)‖ * ‖B.toEuclideanLin (e i)‖ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ Real.sqrt (∑ i, ‖Aᴴ.toEuclideanLin (w i)‖ ^ 2) *
          Real.sqrt (∑ i, ‖B.toEuclideanLin (e i)‖ ^ 2) := hcs
    _ = Matrix.schattenNorm 2 A * Matrix.schattenNorm 2 B := by
        rw [hA, hB, Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 A),
          Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 B)]

/-- Uhlmann state fidelity `F(ρ, σ) = (‖√ρ √σ‖₁)²`. -/
noncomputable def stateFidelity {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) : ℝ :=
  Matrix.schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ) ^ 2

/-- Definitional expansion of `stateFidelity`. -/
theorem stateFidelity_def {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    stateFidelity ρ σ = Matrix.schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ) ^ 2 := by rfl

/-- `stateFidelity ρ σ` is always nonnegative. -/
theorem stateFidelity_nonneg {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    0 ≤ stateFidelity ρ σ := by
  rw [stateFidelity_def]; exact sq_nonneg _

/-- `stateFidelity` is symmetric: `stateFidelity ρ σ = stateFidelity σ ρ`. -/
theorem stateFidelity_comm {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    stateFidelity ρ σ = stateFidelity σ ρ := by
  have hsqrtH : ∀ A : Matrix d d ℂ, (CFC.sqrt A)ᴴ = CFC.sqrt A := fun A ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [stateFidelity_def, stateFidelity_def]
  rw [← Matrix.schattenNorm_conjTranspose (by norm_num : (0 : ℝ) < 1) (CFC.sqrt ρ * CFC.sqrt σ),
    Matrix.conjTranspose_mul, hsqrtH, hsqrtH]

/-- Square-root trace formula for `stateFidelity` when `σ` is positive semidefinite. -/
theorem stateFidelity_eq_sq_re_trace_sqrt {d : Type*} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hσ : σ.PosSemidef) :
    stateFidelity ρ σ = (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re ^ 2 := by
  have hsqrtH : ∀ B : Matrix d d ℂ, (CFC.sqrt B)ᴴ = CFC.sqrt B := fun B ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  rw [stateFidelity_comm, stateFidelity_def]
  let A : Matrix d d ℂ := CFC.sqrt σ * CFC.sqrt ρ
  have habs_eq : CFC.abs A = CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ) := by
    symm
    refine CFC.sqrt_unique ?_ (Matrix.posSemidef_abs A).nonneg
    rw [Matrix.abs_mul_self A]
    simp only [A, Matrix.conjTranspose_mul, hsqrtH, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt σ) (CFC.sqrt σ), CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  have h1 : Matrix.schattenNorm 1 A = (CFC.abs A).trace.re := by
    rw [Matrix.schattenNorm_eq_re_trace_rpow 1 A]
    simp only [div_one, Real.rpow_one, RCLike.re_to_complex]
    rw [CFC.rpow_one (CFC.abs A) (Matrix.posSemidef_abs A).nonneg]
  rw [show Matrix.schattenNorm 1 (CFC.sqrt σ * CFC.sqrt ρ) = (CFC.abs A).trace.re from h1, habs_eq]

/-- Between any two density matrices, `stateFidelity ρ σ ≤ 1`. -/
theorem isDensityMatrix_stateFidelity_le_one {d : Type*} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    stateFidelity ρ σ ≤ 1 := by
  have hsqrtH : ∀ B : Matrix d d ℂ, (CFC.sqrt B)ᴴ = CFC.sqrt B := fun B ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have h2 : ∀ {M : Matrix d d ℂ}, M.IsDensityMatrix → Matrix.schattenNorm 2 (CFC.sqrt M) = 1 :=
    fun {M} hM ↦ by
    rcases Matrix.isDensityMatrix_iff.mp hM with ⟨hM_psd, hM_tr⟩
    have hsq : Matrix.schattenNorm 2 (CFC.sqrt M) ^ 2 = 1 := by
      rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hsqrtH,
        CFC.sqrt_mul_sqrt_self M hM_psd.nonneg, hM_tr, RCLike.re_to_complex, Complex.one_re]
    nlinarith [Matrix.schattenNorm_nonneg 2 (CFC.sqrt M)]
  rw [stateFidelity_def]
  have hle : Matrix.schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ) ≤ 1 := by
    calc Matrix.schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ)
        ≤ Matrix.schattenNorm 2 (CFC.sqrt ρ) * Matrix.schattenNorm 2 (CFC.sqrt σ) :=
          schattenNorm_one_mul_le_schattenNorm_two _ _
      _ = 1 := by rw [h2 hρ, h2 hσ, mul_one]
  nlinarith [Matrix.schattenNorm_nonneg 1 (CFC.sqrt ρ * CFC.sqrt σ)]

/-- Pure-state fidelity `F(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = ‖⟨ψ, φ⟩‖²`. -/
theorem stateFidelity_pureState {d : Type*} [Fintype d] [DecidableEq d] {ψ φ : d → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    stateFidelity (pureState ψ) (pureState φ) = ‖star ψ ⬝ᵥ φ‖ ^ 2 := by
  have hsqrt_pure : ∀ {v : d → ℂ}, star v ⬝ᵥ v = 1 → CFC.sqrt (pureState v) = pureState v :=
    fun hv ↦ CFC.sqrt_unique (by rw [pureState_mul_pureState, hv, one_smul]; rfl)
      (posSemidef_pureState _).nonneg
  let A : Matrix d d ℂ := Matrix.vecMulVec ψ (star φ)
  have hA_mul : Aᴴ * A = pureState φ := by
    ext i j
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      pureState_apply, star_mul', star_star, Pi.star_apply]
    have hsum : ∑ k : d, star (ψ k) * φ i * (ψ k * star (φ j)) =
        (∑ k : d, star (ψ k) * ψ k) * (φ i * star (φ j)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; change (star ψ ⬝ᵥ ψ) * (φ i * star (φ j)) = _; rw [hψ, one_mul]
  have habs_A : CFC.abs A = pureState φ := by
    have hsq : pureState φ * pureState φ = Aᴴ * A := by
      rw [hA_mul, pureState_mul_pureState, hφ, one_smul]; rfl
    have hsqrt_eq : CFC.sqrt (Aᴴ * A) = pureState φ :=
      CFC.sqrt_unique hsq (posSemidef_pureState φ).nonneg
    have habs_sq : CFC.abs A * CFC.abs A = Aᴴ * A := Matrix.abs_mul_self A
    exact (CFC.sqrt_unique habs_sq (Matrix.posSemidef_abs A).nonneg).symm.trans hsqrt_eq
  have h1 : Matrix.schattenNorm 1 A = 1 := by
    rw [Matrix.schattenNorm_eq_re_trace_rpow 1 A]
    simp only [div_one, Real.rpow_one, RCLike.re_to_complex]
    rw [CFC.rpow_one (CFC.abs A) (Matrix.posSemidef_abs A).nonneg, habs_A, trace_pureState, hφ,
      Complex.one_re]
  rw [stateFidelity_def, hsqrt_pure hψ, hsqrt_pure hφ, pureState_mul_pureState,
    Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 1), h1, mul_one]

/-- Gate fidelity `F_{U, E}(ρ) = F(U ρ Uᴴ, E(ρ))` of `E` relative to `U`. -/
noncomputable def gateFidelity {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (E : KrausChannel d) (ρ : Matrix d d ℂ) : ℝ :=
  stateFidelity (U * ρ * Uᴴ) (E.apply ρ)

/-- Definitional expansion of `gateFidelity`. -/
theorem gateFidelity_def {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (E : KrausChannel d) (ρ : Matrix d d ℂ) :
    gateFidelity U E ρ = stateFidelity (U * ρ * Uᴴ) (E.apply ρ) := by rfl

/-- Pure-state reduction `F_{U, E}(|ψ⟩⟨ψ|) = Re ⟨ψ, Uᴴ E(|ψ⟩⟨ψ|) U ψ⟩`. -/
theorem gateFidelity_pureState {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : KrausChannel d)
    {ψ : d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    gateFidelity U E (pureState ψ) =
      (star ψ ⬝ᵥ ((Uᴴ * E.apply (pureState ψ) * U) *ᵥ ψ)).re := by
  let φ : d → ℂ := U *ᵥ ψ
  have hU_unit : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hφ_norm : star φ ⬝ᵥ φ = 1 := by
    simp only [φ, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    rw [Matrix.vecMul_vecMul, hU_unit, Matrix.vecMul_one, hψ]
  let A : Matrix d d ℂ := E.apply (pureState ψ)
  let c : ℂ := star φ ⬝ᵥ (A *ᵥ φ)
  have hc_nonneg : 0 ≤ c :=
    (E.posSemidef_apply (posSemidef_pureState ψ)).dotProduct_mulVec_nonneg φ
  have hc_re : 0 ≤ c.re := (Complex.nonneg_iff.mp hc_nonneg).1
  have hc_coe : (c.re : ℂ) = c :=
    Complex.ext (Complex.ofReal_re c.re)
      ((Complex.ofReal_im c.re).trans (Complex.nonneg_iff.mp hc_nonneg).2)
  have hsqrt_pure : CFC.sqrt (pureState φ) = pureState φ :=
    CFC.sqrt_unique (by rw [pureState_mul_pureState, hφ_norm, one_smul]; rfl)
      (posSemidef_pureState φ).nonneg
  have hsqrt_sand : CFC.sqrt (CFC.sqrt (pureState φ) * A * CFC.sqrt (pureState φ)) =
      (Real.sqrt c.re : ℂ) • pureState φ := by
    rw [hsqrt_pure, pureState_mul_matrix_mul_pureState]
    refine CFC.sqrt_unique ?_ ((posSemidef_pureState φ).smul (Real.sqrt_nonneg c.re)).nonneg
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hc_re, hc_coe,
      pureState_mul_pureState, hφ_norm, one_smul]; rfl
  rw [gateFidelity_def, show U * pureState ψ * Uᴴ = pureState φ from
    mul_pureState_conjTranspose U U ψ,
    stateFidelity_eq_sq_re_trace_sqrt (E.posSemidef_apply (posSemidef_pureState ψ))]
  change (CFC.sqrt (CFC.sqrt (pureState φ) * A * CFC.sqrt (pureState φ))).trace.re ^ 2 = _
  rw [hsqrt_sand, Matrix.trace_smul, trace_pureState φ, hφ_norm, smul_eq_mul, mul_one,
    Complex.ofReal_re, Real.sq_sqrt hc_re]
  simp only [c, φ, A, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_assoc]

private lemma dotProduct_mulVec_eq_trace_pureState_mul {d : Type*} [Fintype d]
    (ψ : d → ℂ) (B : Matrix d d ℂ) : star ψ ⬝ᵥ (B *ᵥ ψ) = (pureState ψ * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pure-state gate fidelity written as `Re Tr[|ψ⟩⟨ψ| Uᴴ E(|ψ⟩⟨ψ|) U]`. -/
theorem gateFidelity_pureState_eq_trace {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : KrausChannel d)
    {ψ : d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    gateFidelity U E (pureState ψ) =
      (pureState ψ * (Uᴴ * E.apply (pureState ψ) * U)).trace.re := by
  rw [gateFidelity_pureState hU E hψ, dotProduct_mulVec_eq_trace_pureState_mul]

/-- Haar-averaged gate fidelity `F_{avg}(E, U)` over pure input states `V |ψ₀⟩`. -/
noncomputable def avgGateFidelity {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix d d ℂ) (E : KrausChannel d) : ℝ :=
  ∫ V : Matrix.unitaryGroup d ℂ,
    gateFidelity U E
      ((V : Matrix d d ℂ) * pureState (Pi.single (Classical.arbitrary d) 1) * (V : Matrix d d ℂ)ᴴ)
    ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)

/-- Definitional expansion of `avgGateFidelity`. -/
theorem avgGateFidelity_def {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix d d ℂ) (E : KrausChannel d) :
    avgGateFidelity U E =
      ∫ V : Matrix.unitaryGroup d ℂ,
        gateFidelity U E
          ((V : Matrix d d ℂ) * pureState (Pi.single (Classical.arbitrary d) 1) *
            (V : Matrix d d ℂ)ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by rfl

/-- Two Kraus channels with identical matrix actions have equal `avgGateFidelity`. -/
theorem avgGateFidelity_congr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix d d ℂ) {E₁ E₂ : KrausChannel d}
    (h : ∀ ρ : Matrix d d ℂ, E₁.apply ρ = E₂.apply ρ) :
    avgGateFidelity U E₁ = avgGateFidelity U E₂ := by
  simp only [avgGateFidelity_def, gateFidelity_def, h]

private lemma exists_unitary_mulVec_single_eq {d : Type*} [Fintype d] [DecidableEq d]
    (i₀ : d) {ψ : d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ W : Matrix.unitaryGroup d ℂ, (W : Matrix d d ℂ) *ᵥ Pi.single i₀ 1 = ψ := by
  let u : EuclideanSpace ℂ d := (WithLp.equiv 2 (d → ℂ)).symm ψ
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, show ∑ i : d, ‖u.ofLp i‖ ^ 2 = 1 from
      sum_norm_sq_eq_one_of_star_dotProduct hψ, Real.sqrt_one]
  have horth : Orthonormal ℂ (({i₀} : Set d).domRestrict (fun _ : d ↦ u)) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : (⟨a, ha⟩ : ({i₀} : Set d)) = ⟨b, hb⟩ :=
      Subtype.ext ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
    rw [ite_eq_left hab]; change inner ℂ u u = 1; rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let W : Matrix d d ℂ := Matrix.of fun j i ↦ (b i).ofLp j
  have hW : W ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; ext a c
    have horth_ac := orthonormal_iff_ite.mp b.orthonormal a c
    have hinner : (Wᴴ * W) a c = inner ℂ (b a) (b c) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    rw [hinner, horth_ac, Matrix.one_apply]
  refine ⟨⟨W, hW⟩, ?_⟩; ext j
  change (W *ᵥ Pi.single i₀ 1) j = ψ j
  simp [Matrix.mulVec, W, hb i₀ (Set.mem_singleton i₀), u]

/-- `avgGateFidelity U E` is independent of the choice of normalized reference pure state `ψ`. -/
theorem avgGateFidelity_eq_integral_pureState {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix d d ℂ) (E : KrausChannel d) {ψ : d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    avgGateFidelity U E =
      ∫ V : Matrix.unitaryGroup d ℂ, gateFidelity U E (pureState ((V : Matrix d d ℂ) *ᵥ ψ))
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
  let i₀ : d := Classical.arbitrary d
  obtain ⟨W, hW⟩ := exists_unitary_mulVec_single_eq i₀ hψ
  rw [avgGateFidelity_def]
  have hfun : (fun V : Matrix.unitaryGroup d ℂ ↦
      gateFidelity U E (pureState ((V : Matrix d d ℂ) *ᵥ ψ))) =
      fun V : Matrix.unitaryGroup d ℂ ↦
        gateFidelity U E (((V * W : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) *
          pureState (Pi.single i₀ 1) * ((V * W : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ) :=
    funext fun V ↦ by
      have hvw : ((V * W : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) *ᵥ Pi.single i₀ 1 =
          (V : Matrix d d ℂ) *ᵥ ψ := by rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hW]
      rw [mul_pureState_conjTranspose, hvw]; rfl
  rw [hfun]
  exact (Matrix.integral_unitaryGroup_mul_right
    (fun V : Matrix.unitaryGroup d ℂ ↦
      gateFidelity U E
        ((V : Matrix d d ℂ) * pureState (Pi.single i₀ 1) * (V : Matrix d d ℂ)ᴴ)) W).symm

/-- Expectation-value integral form of `avgGateFidelity U E` for unitary `U` and normalized `ψ`. -/
theorem avgGateFidelity_eq_integral_quadForm {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : KrausChannel d)
    {ψ : d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    avgGateFidelity U E =
      ∫ V : Matrix.unitaryGroup d ℂ,
        (star ((V : Matrix d d ℂ) *ᵥ ψ) ⬝ᵥ
          ((Uᴴ * E.apply (pureState ((V : Matrix d d ℂ) *ᵥ ψ)) * U) *ᵥ
            ((V : Matrix d d ℂ) *ᵥ ψ))).re
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
  rw [avgGateFidelity_eq_integral_pureState U E hψ]; congr 1; funext V
  have hVψ : star ((V : Matrix d d ℂ) *ᵥ ψ) ⬝ᵥ ((V : Matrix d d ℂ) *ᵥ ψ) = 1 := by
    have hV : (V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp V.2
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    rw [Matrix.vecMul_vecMul, hV, Matrix.vecMul_one, hψ]
  exact gateFidelity_pureState hU E hVψ

/-- Average gate error rate `p = 1 - F_{avg}(E, U)`. -/
noncomputable def gateErrorRate {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix d d ℂ) (E : KrausChannel d) : ℝ := 1 - avgGateFidelity U E

/-- Definitional expansion of `gateErrorRate`. -/
theorem gateErrorRate_def {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : Matrix d d ℂ) (E : KrausChannel d) : gateErrorRate U E = 1 - avgGateFidelity U E := by rfl

/-- Reduction to the identity gate: `F_{avg}(E, U) = F_{avg}(Uᴴ ∘ E, I)`. -/
theorem avgGateFidelity_eq_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : KrausChannel d) :
    avgGateFidelity U E = avgGateFidelity 1 ((KrausChannel.ofUnitary Uᴴ).comp E) := by
  let ψ : d → ℂ := Pi.single (Classical.arbitrary d) 1
  have hψ : star ψ ⬝ᵥ ψ = 1 := by simp [ψ]
  rw [avgGateFidelity_eq_integral_quadForm hU E hψ,
    avgGateFidelity_eq_integral_quadForm (one_mem _) ((KrausChannel.ofUnitary Uᴴ).comp E) hψ]
  congr 1; funext V; simp [KrausChannel.apply_comp, KrausChannel.apply_ofUnitary]

/-- Process (entanglement) fidelity `F_{pro}(E, U) = ∑ k, ‖Tr[Uᴴ M_k] / t‖²`. -/
noncomputable def processFidelity {d : Type*} [Fintype d]
    (U : Matrix d d ℂ) (E : KrausChannel d) : ℝ :=
  (E.kraus.map fun M ↦ ‖(Uᴴ * M).trace / (Fintype.card d : ℂ)‖ ^ 2).sum

/-- Definitional expansion of `processFidelity`. -/
theorem processFidelity_def {d : Type*} [Fintype d] (U : Matrix d d ℂ) (E : KrausChannel d) :
    processFidelity U E =
      (E.kraus.map fun M ↦ ‖(Uᴴ * M).trace / (Fintype.card d : ℂ)‖ ^ 2).sum := by rfl

/-- Process fidelity of `E` with respect to `U` equals `processFidelity 1 (Uᴴ ∘ E)`. -/
theorem processFidelity_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (E : KrausChannel d) :
    processFidelity U E = processFidelity 1 ((KrausChannel.ofUnitary Uᴴ).comp E) := by
  rw [processFidelity_def, processFidelity_def, KrausChannel.kraus_comp,
    KrausChannel.kraus_ofUnitary]
  simp [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def]

/-- Process fidelity in terms of the superoperator trace: `F_{pro}(1, E) = Re Tr[S_E] / t²`. -/
theorem processFidelity_eq_trace_superoperator {d : Type*} [Fintype d] [DecidableEq d]
    (E : KrausChannel d) :
    processFidelity 1 E = (superoperator E).trace.re / ((Fintype.card d : ℝ) ^ 2) := by
  rw [processFidelity_def, superoperator_eq_sum, trace_list_sum]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, List.map_map, Function.comp_def,
    Matrix.trace_kronecker, trace_map_star]
  have hterm : ∀ M : Matrix d d ℂ, ‖M.trace / (Fintype.card d : ℂ)‖ ^ 2 =
      (star M.trace * M.trace).re / ((Fintype.card d : ℝ) ^ 2) := fun M ↦ by
    rw [norm_div, div_pow, Complex.norm_natCast, ← Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_re (Complex.normSq M.trace), ← Complex.mul_conj, ← Complex.star_def,
      mul_comm M.trace (star M.trace)]
  simp_rw [hterm]
  induction E.kraus with
  | nil => simp
  | cons M t ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, ih, add_div]

/-- Process fidelity of `E` relative to `U` via the superoperator of `Uᴴ ∘ E`. -/
theorem processFidelity_eq_trace_superoperator_comp {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (E : KrausChannel d) :
    processFidelity U E =
      (superoperator ((KrausChannel.ofUnitary Uᴴ).comp E)).trace.re /
        ((Fintype.card d : ℝ) ^ 2) := by
  rw [processFidelity_eq_one, processFidelity_eq_trace_superoperator]

/-! #### Horodecki–Nielsen Formula and Superoperator Trace Relations -/

private lemma sum_fin_eq_list_sum_map {α M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → M) :
    (∑ k : Fin l.length, f l[k]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons]
    exact congrArg (f a + ·) ih

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    obtain ⟨hft, hsum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact hfa.add hft
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add hfa hft, hsum]

/-- **Horodecki–Nielsen average gate fidelity formula**:
`F_{avg}(1, E) = (t * F_{pro}(1, E) + 1) / (t + 1)`. -/
theorem avgGateFidelity_one_eq_horodecki_nielsen {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {E : KrausChannel d} (hE : E.IsValid) :
    avgGateFidelity 1 E =
      ((Fintype.card d : ℝ) * processFidelity 1 E + 1) / ((Fintype.card d : ℝ) + 1) := by
  let ψ : d → ℂ := Pi.single (Classical.arbitrary d) 1
  have hψ : star ψ ⬝ᵥ ψ = 1 := by simp [ψ]
  let ρ₀ : Matrix d d ℂ := pureState ψ
  have hρ₀H : ρ₀.IsHermitian := isHermitian_pureState ψ
  have hρ₀tr : ρ₀.trace = 1 := by simp [ρ₀, hψ]
  have hρ₀idem : ρ₀ * ρ₀ = ρ₀ := by
    rw [pureState_mul_pureState, hψ, one_smul]; rfl
  have hterm_quad : ∀ (V : Matrix.unitaryGroup d ℂ) (M : Matrix d d ℂ),
      (star ((V : Matrix d d ℂ) *ᵥ ψ) ⬝ᵥ
          ((M * pureState ((V : Matrix d d ℂ) *ᵥ ψ) * Mᴴ) *ᵥ ((V : Matrix d d ℂ) *ᵥ ψ))).re =
        ‖((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ * M).trace‖ ^ 2 := fun V M ↦ by
    let φ : d → ℂ := (V : Matrix d d ℂ) *ᵥ ψ
    have hVρ : (V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ = pureState φ :=
      mul_pureState_conjTranspose (V : Matrix d d ℂ) (V : Matrix d d ℂ) ψ
    have hMφ : M * pureState φ * Mᴴ = pureState (M *ᵥ φ) :=
      mul_pureState_conjTranspose M M φ
    have hvec : ∀ v : d → ℂ, pureState v *ᵥ φ = (star v ⬝ᵥ φ) • v := fun v ↦ by
      ext i
      simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hconj : star (M *ᵥ φ) ⬝ᵥ φ = star (star φ ⬝ᵥ (M *ᵥ φ)) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    change (star φ ⬝ᵥ ((M * pureState φ * Mᴴ) *ᵥ φ)).re = _
    rw [hMφ, hvec (M *ᵥ φ), dotProduct_smul, smul_eq_mul, mul_comm, hconj, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      dotProduct_mulVec_eq_trace_pureState_mul φ M, hVρ]
  have hint_eq : ∀ V : Matrix.unitaryGroup d ℂ,
      (star ((V : Matrix d d ℂ) *ᵥ ψ) ⬝ᵥ
          (((1 : Matrix d d ℂ)ᴴ * E.apply (pureState ((V : Matrix d d ℂ) *ᵥ ψ)) * 1) *ᵥ
            ((V : Matrix d d ℂ) *ᵥ ψ))).re =
        ∑ k : Fin E.kraus.length,
          ‖((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ * E.kraus[k]).trace‖ ^ 2 := fun V ↦ by
    let φ : d → ℂ := (V : Matrix d d ℂ) *ᵥ ψ
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, KrausChannel.apply_def,
      list_sum_mulVec, dotProduct_list_sum, List.map_map, Function.comp_def]
    have hre_list : ∀ l : List ℂ, l.sum.re = (l.map Complex.re).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons z t ih => simp [List.map_cons, List.sum_cons, ih]
    rw [hre_list, List.map_map, Function.comp_def, ← sum_fin_eq_list_sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ hterm_quad V E.kraus[k]
  have hint_int : ∀ k : Fin E.kraus.length,
      Integrable (fun V : Matrix.unitaryGroup d ℂ ↦
        ‖((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ * E.kraus[k]).trace‖ ^ 2)
        (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) := fun k ↦
    TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ) ⟨_, by
      refine Continuous.pow ?_ 2
      exact Continuous.norm <|
        ((continuous_subtype_val.mul continuous_const).mul
          continuous_subtype_val.matrix_conjTranspose).mul continuous_const |>.matrix_trace⟩
  rw [avgGateFidelity_eq_integral_quadForm (one_mem _) E hψ]
  simp_rw [hint_eq]
  rw [(integrable_and_integral_finset_sum Finset.univ fun k _ ↦ hint_int k).2]
  simp_rw [Matrix.integral_unitaryGroup_normSq_trace_conj_mul hρ₀H hρ₀tr hρ₀idem,
    ← Finset.mul_sum, Finset.sum_add_distrib, RCLike.re_to_complex]
  have hsum_valid : (∑ k : Fin E.kraus.length, (E.kraus[k]ᴴ * E.kraus[k]).trace.re) =
      (Fintype.card d : ℝ) := by
    rw [sum_fin_eq_list_sum_map E.kraus fun M ↦ (Mᴴ * M).trace.re]
    have hre_list : ∀ l : List ℂ, (l.map Complex.re).sum = l.sum.re := fun l ↦ by
      induction l with
      | nil => simp
      | cons z t ih => simp [List.map_cons, List.sum_cons, ih]
    have h1 : (E.kraus.map fun M ↦ (Mᴴ * M).trace.re).sum =
        ((E.kraus.map fun M ↦ Mᴴ * M).sum).trace.re := by
      rw [trace_list_sum, List.map_map, ← hre_list, List.map_map]; rfl
    rw [h1, (KrausChannel.isValid_iff E).mp hE, Matrix.trace_one, Complex.natCast_re]
  have hsum_tr : (∑ k : Fin E.kraus.length, ‖E.kraus[k].trace‖ ^ 2) =
      (Fintype.card d : ℝ) ^ 2 * processFidelity 1 E := by
    rw [sum_fin_eq_list_sum_map E.kraus fun M ↦ ‖M.trace‖ ^ 2, processFidelity_def,
      ← list_sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun M _ ↦ ?_
    have ht : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, norm_div, div_pow, Complex.norm_natCast]
    field_simp [ht]
  rw [hsum_valid, hsum_tr]
  have ht : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ht, ht1]
  ring

/-- Average gate fidelity via superoperator trace:
`F_{avg}(E, U) = Re Tr[S_{Uᴴ ∘ E}] / (t(t + 1)) + 1 / (t + 1)`. -/
theorem avgGateFidelity_eq_trace_superoperator {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    {E : KrausChannel d} (hE : E.IsValid) :
    avgGateFidelity U E =
      (superoperator ((KrausChannel.ofUnitary Uᴴ).comp E)).trace.re /
        ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)) +
        1 / ((Fintype.card d : ℝ) + 1) := by
  let E' := (KrausChannel.ofUnitary Uᴴ).comp E
  have hU' : Uᴴ ∈ Matrix.unitaryGroup d ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  have hE' : E'.IsValid := KrausChannel.isValid_comp (KrausChannel.isValid_ofUnitary hU') hE
  rw [avgGateFidelity_eq_one hU E, avgGateFidelity_one_eq_horodecki_nielsen hE',
    processFidelity_eq_trace_superoperator E']
  have ht : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [E']; field_simp [ht, ht1]

/-- Average gate fidelity for the identity target gate via superoperator trace. -/
theorem avgGateFidelity_one_eq_trace_superoperator {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {E : KrausChannel d} (hE : E.IsValid) :
    avgGateFidelity 1 E =
      (superoperator E).trace.re / ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)) +
        1 / ((Fintype.card d : ℝ) + 1) := by
  rw [avgGateFidelity_one_eq_horodecki_nielsen hE, processFidelity_eq_trace_superoperator E]
  have ht : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ht, ht1]

/-- Average gate error rate relation `1 - p = Re Tr[S_{Uᴴ ∘ E}] / (t(t + 1)) + 1 / (t + 1)`. -/
theorem gateErrorRate_eq_trace_superoperator {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    {E : KrausChannel d} (hE : E.IsValid) :
    1 - gateErrorRate U E =
      (superoperator ((KrausChannel.ofUnitary Uᴴ).comp E)).trace.re /
        ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)) +
        1 / ((Fintype.card d : ℝ) + 1) := by
  rw [gateErrorRate_def, sub_sub_cancel, avgGateFidelity_eq_trace_superoperator hU hE]

/-- Average gate error rate relation for the identity gate. -/
theorem gateErrorRate_one_eq_trace_superoperator {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {E : KrausChannel d} (hE : E.IsValid) :
    1 - gateErrorRate 1 E =
      (superoperator E).trace.re / ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)) +
        1 / ((Fintype.card d : ℝ) + 1) := by
  rw [gateErrorRate_def, sub_sub_cancel, avgGateFidelity_one_eq_trace_superoperator hE]

end Fidelities

end Papers.arxiv_2405_19891
