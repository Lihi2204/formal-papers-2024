module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Lonigro, Fattah Sakuldee, Łukasz
   Cywiński, Dariusz Chruściński, Piotr Szańkowski, "Double or nothing: a Kolmogorov extension
   theorem for multitime (bi)probabilities in quantum mechanics", arXiv:2402.01218 (v1),
   https://arxiv.org/abs/2402.01218, DOI: https://doi.org/10.22331/q-2024-08-27-1447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.UnitaryPropagator
public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Quantum Bi-Probabilities, Diagonal Sequential Probabilities, and Mesh Refinement

This module formalizes the finite-dimensional quantum dynamical setup and fundamental algebraic,
positivity, and refinement properties of multitime quantum bi-probabilities from Section 3
(through Definition 3.4 and Lemma 3.5) of Lonigro, Sakuldee, Cywiński, Chruściński, and
Szańkowski (`arXiv:2402.01218v1`).

## Main declarations

- **Ordered finite products**: `leftOrderedFinProd` and `rightOrderedFinProd` over `Fin n` in a
  monoid, with adjoint reversal (`star_leftOrderedFinProd`, `star_rightOrderedFinProd`),
  unit elimination (`leftOrderedFinProd_update_one`, `rightOrderedFinProd_update_one`),
  single-slot linearity (`sum_leftOrderedFinProd_update`, `sum_rightOrderedFinProd_update`), and
  tensor-sum factorization (`sum_leftOrderedFinProd_pi`, `sum_rightOrderedFinProd_pi`).
- **Unitary propagator and Heisenberg-evolved PVM**: `unitaryPropagator` (wrapping
  `TauCeti.linearPropagator` for `-i H(t)`) with unitarity, cocycle, adjoint reversal, isometry,
  and differential-equation properties, and `evolvedProj` with
  `isProjectiveMeasurement_evolvedProj`.
- **Quantum bi-probabilities and diagonal probabilities**: `quantumBiProb`, `quantumProb`, and
  `biProbL1Norm`.
- **Basic properties of quantum bi-probabilities** (`prop:properties_quantum_bi-probs`):
  normalization (`quantumBiProb_sum_eq_one`), causality (`quantumBiProb_causality`,
  `quantumBiProb_eq_ite_last`), positive semidefiniteness (`quantumBiProb_posSemidef`), and
  bi-consistency (`quantumBiProb_biConsistent`).
- **Diagonal measurement probabilities and non-uniform bound** (`prop:diagonal_part`,
  `eq:nonuniform_bound`): nonnegativity and normalization (`quantumProb_nonneg`,
  `quantumProb_sum_eq_one`), Cauchy–Schwarz bi-probability bounding
  (`norm_quantumBiProb_le_sqrt_mul_sqrt`), causality of measurements (`quantumProb_sum_last`),
  measurement inconsistency (`quantumProb_inconsistency`), and the cardinality power bound
  (`biProbL1Norm_quantumBiProb_le_card_pow`).
- **Time mesh refinement** (`def:refinement`, `lemma:refinement`): `IsTimeMeshRefinement`,
  general bi-consistent monotonicity (`biProbL1Norm_le_of_orderEmbedding_of_biConsistent`), and
  specializations (`biProbL1Norm_le_of_orderEmbedding`,
  `biProbL1Norm_le_of_isTimeMeshRefinement`).

## Source correspondence

- Source paper: `arXiv:2402.01218v1` (`manuscript.tex`).
- Section 3 setup ↔
  `leftOrderedFinProd`, `rightOrderedFinProd`, `unitaryPropagator`, `evolvedProj`,
  `quantumBiProb`, `quantumProb`, `biProbL1Norm`.
- `\label{prop:properties_quantum_bi-probs}` ↔
  `quantumBiProb_sum_eq_one`, `quantumBiProb_causality`, `quantumBiProb_eq_ite_last`,
  `quantumBiProb_posSemidef`, `quantumBiProb_biConsistent`.
- `\label{prop:diagonal_part}` and `\label{eq:nonuniform_bound}` ↔
  `quantumProb_nonneg`, `quantumProb_sum_eq_one`, `norm_quantumBiProb_le_sqrt_mul_sqrt`,
  `quantumProb_sum_last`, `quantumProb_inconsistency`, `biProbL1Norm_quantumBiProb_le_card_pow`.
- `\label{def:refinement}` and `\label{lemma:refinement}` ↔ `IsTimeMeshRefinement`,
  `biProbL1Norm_le_of_orderEmbedding_of_biConsistent`, `biProbL1Norm_le_of_orderEmbedding`,
  `biProbL1Norm_le_of_isTimeMeshRefinement`.

## Formalization Notes

None.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_01218

open scoped InnerProductSpace ComplexOrder

/-! ### Ordered finite products on `Fin n` -/

section OrderedFinProd

/-- Left-ordered finite product `A (n - 1) * ⋯ * A 0` of a `Fin n`-indexed family in a monoid. -/
def leftOrderedFinProd {M : Type*} [Monoid M] : ∀ {n : ℕ}, (Fin n → M) → M
  | 0, _ => 1
  | _ + 1, A => A (Fin.last _) * leftOrderedFinProd (A ∘ Fin.castSucc)

/-- Right-ordered finite product `A 0 * ⋯ * A (n - 1)` of a `Fin n`-indexed family in a monoid. -/
def rightOrderedFinProd {M : Type*} [Monoid M] : ∀ {n : ℕ}, (Fin n → M) → M
  | 0, _ => 1
  | _ + 1, A => rightOrderedFinProd (A ∘ Fin.castSucc) * A (Fin.last _)

/-- Empty left-ordered finite product equals `1`. -/
@[simp] theorem leftOrderedFinProd_zero {M : Type*} [Monoid M] (A : Fin 0 → M) :
    leftOrderedFinProd A = 1 := rfl

/-- Successor recursion for `leftOrderedFinProd`. -/
@[simp] theorem leftOrderedFinProd_succ {M : Type*} [Monoid M] {n : ℕ} (A : Fin (n + 1) → M) :
    leftOrderedFinProd A = A (Fin.last n) * leftOrderedFinProd (A ∘ Fin.castSucc) := rfl

/-- Empty right-ordered finite product equals `1`. -/
@[simp] theorem rightOrderedFinProd_zero {M : Type*} [Monoid M] (A : Fin 0 → M) :
    rightOrderedFinProd A = 1 := rfl

/-- Successor recursion for `rightOrderedFinProd`. -/
@[simp] theorem rightOrderedFinProd_succ {M : Type*} [Monoid M] {n : ℕ} (A : Fin (n + 1) → M) :
    rightOrderedFinProd A = rightOrderedFinProd (A ∘ Fin.castSucc) * A (Fin.last n) := rfl

/-- The left-ordered finite product of the constant `1` family equals `1`. -/
@[simp] theorem leftOrderedFinProd_one {M : Type*} [Monoid M] {n : ℕ} :
    leftOrderedFinProd (fun _ : Fin n ↦ (1 : M)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.comp_def, ih]

/-- The right-ordered finite product of the constant `1` family equals `1`. -/
@[simp] theorem rightOrderedFinProd_one {M : Type*} [Monoid M] {n : ℕ} :
    rightOrderedFinProd (fun _ : Fin n ↦ (1 : M)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.comp_def, ih]

/-- Adjoint of a left-ordered finite product reverses the multiplication order. -/
@[simp] theorem star_leftOrderedFinProd {M : Type*} [Monoid M] [StarMul M] {n : ℕ} (A : Fin n → M) :
    star (leftOrderedFinProd A) = rightOrderedFinProd (fun i ↦ star (A i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [star_mul, ih, Function.comp_def]

/-- Adjoint of a right-ordered finite product reverses the multiplication order. -/
@[simp] theorem star_rightOrderedFinProd {M : Type*} [Monoid M] [StarMul M] {n : ℕ}
    (A : Fin n → M) :
    star (rightOrderedFinProd A) = leftOrderedFinProd (fun i ↦ star (A i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [star_mul, ih, Function.comp_def]

/-- For a family of self-adjoint elements, the adjoint of `leftOrderedFinProd` equals
`rightOrderedFinProd`. -/
theorem star_leftOrderedFinProd_of_isSelfAdjoint {M : Type*} [Monoid M] [StarMul M] {n : ℕ}
    {A : Fin n → M} (hA : ∀ i, IsSelfAdjoint (A i)) :
    star (leftOrderedFinProd A) = rightOrderedFinProd A := by
  rw [star_leftOrderedFinProd]
  exact congr_arg rightOrderedFinProd (funext fun i ↦ (hA i).star_eq)

/-- For a family of self-adjoint elements, the adjoint of `rightOrderedFinProd` equals
`leftOrderedFinProd`. -/
theorem star_rightOrderedFinProd_of_isSelfAdjoint {M : Type*} [Monoid M] [StarMul M] {n : ℕ}
    {A : Fin n → M} (hA : ∀ i, IsSelfAdjoint (A i)) :
    star (rightOrderedFinProd A) = leftOrderedFinProd A := by
  rw [star_rightOrderedFinProd]
  exact congr_arg leftOrderedFinProd (funext fun i ↦ (hA i).star_eq)

private lemma update_castSucc_comp_castSucc {α : Type*} {n : ℕ} (A : Fin (n + 1) → α)
    (i : Fin n) (x : α) :
    (Function.update A i.castSucc x) ∘ Fin.castSucc = Function.update (A ∘ Fin.castSucc) i x := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · have hk' : k.castSucc ≠ i.castSucc := fun h ↦ hk (Fin.castSucc_injective _ h)
    simp [Function.comp_def, hk, hk']

private lemma update_last_comp_castSucc {α : Type*} {n : ℕ} (A : Fin (n + 1) → α) (x : α) :
    (Function.update A (Fin.last n) x) ∘ Fin.castSucc = A ∘ Fin.castSucc := by
  funext k
  simp [Fin.castSucc_ne_last]

/-- Replacing the `j`-th entry of a `Fin (n + 1)`-indexed family by `1` drops that factor from
`leftOrderedFinProd`. -/
theorem leftOrderedFinProd_update_one {M : Type*} [Monoid M] {n : ℕ}
    (A : Fin (n + 1) → M) (j : Fin (n + 1)) :
    leftOrderedFinProd (Function.update A j 1) = leftOrderedFinProd (A ∘ j.succAbove) := by
  induction n with
  | zero =>
    obtain rfl := Fin.eq_zero j; simp
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ j
    · rw [leftOrderedFinProd_succ, Function.update_self, one_mul, update_last_comp_castSucc,
        Fin.succAbove_last]
    · intro i
      rw [leftOrderedFinProd_succ, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
        update_castSucc_comp_castSucc, ih (A ∘ Fin.castSucc) i, leftOrderedFinProd_succ]
      congr 1
      · simp
      · exact congr_arg leftOrderedFinProd (funext fun k ↦ by simp)

/-- Replacing the `j`-th entry of a `Fin (n + 1)`-indexed family by `1` drops that factor from
`rightOrderedFinProd`. -/
theorem rightOrderedFinProd_update_one {M : Type*} [Monoid M] {n : ℕ}
    (A : Fin (n + 1) → M) (j : Fin (n + 1)) :
    rightOrderedFinProd (Function.update A j 1) = rightOrderedFinProd (A ∘ j.succAbove) := by
  induction n with
  | zero =>
    obtain rfl := Fin.eq_zero j; simp
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ j
    · rw [rightOrderedFinProd_succ, Function.update_self, mul_one, update_last_comp_castSucc,
        Fin.succAbove_last]
    · intro i
      rw [rightOrderedFinProd_succ, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
        update_castSucc_comp_castSucc, ih (A ∘ Fin.castSucc) i, rightOrderedFinProd_succ]
      congr 1
      · exact congr_arg rightOrderedFinProd (funext fun k ↦ by simp)
      · simp

/-- `leftOrderedFinProd` is additive in each single slot `j`. -/
theorem sum_leftOrderedFinProd_update {M ι : Type*} [Semiring M] {n : ℕ}
    (A : Fin (n + 1) → M) (j : Fin (n + 1)) (s : Finset ι) (B : ι → M) :
    ∑ x ∈ s, leftOrderedFinProd (Function.update A j (B x)) =
      leftOrderedFinProd (Function.update A j (∑ x ∈ s, B x)) := by
  induction n with
  | zero =>
    obtain rfl := Fin.eq_zero j; simp
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ j
    · simp_rw [leftOrderedFinProd_succ, Function.update_self, update_last_comp_castSucc,
        Finset.sum_mul]
    · intro i
      have hstep : ∀ y : M,
          leftOrderedFinProd (Function.update A i.castSucc y) =
            A (Fin.last (n + 1)) * leftOrderedFinProd (Function.update (A ∘ Fin.castSucc) i y) :=
        fun y ↦ by
          rw [leftOrderedFinProd_succ, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
            update_castSucc_comp_castSucc]
      simp_rw [hstep, ← Finset.mul_sum, ih (A ∘ Fin.castSucc) i]

/-- `rightOrderedFinProd` is additive in each single slot `j`. -/
theorem sum_rightOrderedFinProd_update {M ι : Type*} [Semiring M] {n : ℕ}
    (A : Fin (n + 1) → M) (j : Fin (n + 1)) (s : Finset ι) (B : ι → M) :
    ∑ x ∈ s, rightOrderedFinProd (Function.update A j (B x)) =
      rightOrderedFinProd (Function.update A j (∑ x ∈ s, B x)) := by
  induction n with
  | zero =>
    obtain rfl := Fin.eq_zero j; simp
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ j
    · simp_rw [rightOrderedFinProd_succ, Function.update_self, update_last_comp_castSucc,
        Finset.mul_sum]
    · intro i
      have hstep : ∀ y : M,
          rightOrderedFinProd (Function.update A i.castSucc y) =
            rightOrderedFinProd (Function.update (A ∘ Fin.castSucc) i y) * A (Fin.last (n + 1)) :=
        fun y ↦ by
          rw [rightOrderedFinProd_succ, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
            update_castSucc_comp_castSucc]
      simp_rw [hstep, ← Finset.sum_mul, ih (A ∘ Fin.castSucc) i]

/-- Summing `leftOrderedFinProd` over all tuples `f : Fin n → Ω` factors as the left-ordered
product of coordinatewise sums. -/
theorem sum_leftOrderedFinProd_pi {M Ω : Type*} [Semiring M] [Fintype Ω] {n : ℕ}
    (A : Fin n → Ω → M) :
    ∑ f : Fin n → Ω, leftOrderedFinProd (fun i ↦ A i (f i)) =
      leftOrderedFinProd (fun i ↦ ∑ x : Ω, A i x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Ω))
      (fun p ↦ A (Fin.last n) p.1 * leftOrderedFinProd (fun i ↦ A i.castSucc (p.2 i)))
      (fun f ↦ leftOrderedFinProd (fun i ↦ A i (f i)))
      (fun p ↦ by simp [Function.comp_def])]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, ih (fun i ↦ A i.castSucc)]
    rfl

/-- Summing `rightOrderedFinProd` over all tuples `f : Fin n → Ω` factors as the right-ordered
product of coordinatewise sums. -/
theorem sum_rightOrderedFinProd_pi {M Ω : Type*} [Semiring M] [Fintype Ω] {n : ℕ}
    (A : Fin n → Ω → M) :
    ∑ f : Fin n → Ω, rightOrderedFinProd (fun i ↦ A i (f i)) =
      rightOrderedFinProd (fun i ↦ ∑ x : Ω, A i x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Ω))
      (fun p ↦ rightOrderedFinProd (fun i ↦ A i.castSucc (p.2 i)) * A (Fin.last n) p.1)
      (fun f ↦ rightOrderedFinProd (fun i ↦ A i (f i)))
      (fun p ↦ by simp [Function.comp_def])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only
    rw [← Finset.sum_mul_sum, ih (fun i ↦ A i.castSucc)]
    rfl

/-- Coercion from continuous linear endomorphisms to linear endomorphisms on a finite-dimensional
complex inner product space preserves the Hilbert-space adjoint (`star`). -/
theorem toLinearMap_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    (star T).toLinearMap = star T.toLinearMap := by
  apply LinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
  change ⟪(ContinuousLinearMap.adjoint T) x, y⟫_ℂ = ⟪(LinearMap.adjoint T.toLinearMap) x, y⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
  rfl

end OrderedFinProd

/-! ### Unitary propagator and Heisenberg-evolved projective measurements -/

section UnitaryEvolutionDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two-parameter unitary propagator `U_{t, t'}` generated by a time-dependent Hamiltonian
`ham : ℝ → (H →L[ℂ] H)` via the Dyson linear propagator of `-i · ham`. -/
def unitaryPropagator (ham : ℝ → (H →L[ℂ] H)) (t t' : ℝ) : H →L[ℂ] H :=
  TauCeti.linearPropagator (fun s ↦ (-Complex.I) • ham s) t t'

/-- Definitional unfolding of `unitaryPropagator`. -/
theorem unitaryPropagator_def (ham : ℝ → (H →L[ℂ] H)) (t t' : ℝ) :
    unitaryPropagator ham t t' = TauCeti.linearPropagator (fun s ↦ (-Complex.I) • ham s) t t' :=
  rfl

/-- Heisenberg-picture evolution of a finitely supported operator family `P` at time `t`,
mapping each outcome `f` to `U_{0, t} P(f) U_{t, 0}`. -/
def evolvedProj {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (P : Ω →₀ (H →ₗ[ℂ] H)) (t : ℝ) :
    Ω →₀ (H →ₗ[ℂ] H) :=
  P.mapRange
    (fun T ↦ (unitaryPropagator ham 0 t).toLinearMap * T *
      (unitaryPropagator ham t 0).toLinearMap)
    (by simp)

/-- Definitional unfolding of `evolvedProj`. -/
theorem evolvedProj_def {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (P : Ω →₀ (H →ₗ[ℂ] H)) (t : ℝ) :
    evolvedProj ham P t =
      P.mapRange
        (fun T ↦ (unitaryPropagator ham 0 t).toLinearMap * T *
          (unitaryPropagator ham t 0).toLinearMap)
        (by simp) :=
  rfl

/-- Evaluation of a Heisenberg-evolved projector family at an outcome `f`. -/
@[simp] theorem evolvedProj_apply {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (P : Ω →₀ (H →ₗ[ℂ] H))
    (t : ℝ) (f : Ω) :
    evolvedProj ham P t f =
      (unitaryPropagator ham 0 t).toLinearMap * P f * (unitaryPropagator ham t 0).toLinearMap :=
  rfl

private lemma continuous_neg_I_smul {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) :
    Continuous (fun s ↦ (-Complex.I) • ham s) :=
  hcont.const_smul (-Complex.I)

end UnitaryEvolutionDefs

section UnitaryEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma star_neg_I_smul {ham : ℝ → (H →L[ℂ] H)}
    (hsa : ∀ s, IsSelfAdjoint (ham s)) (s : ℝ) :
    star ((-Complex.I) • ham s) = -((-Complex.I) • ham s) := by
  rw [star_smul, (hsa s).star_eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul,
    neg_neg]

/-- For a continuous self-adjoint Hamiltonian path, the propagator takes unitary values. -/
theorem unitaryPropagator_mem_unitary {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) (t t' : ℝ) :
    unitaryPropagator ham t t' ∈ unitary (H →L[ℂ] H) :=
  TauCeti.linearPropagator_mem_unitary (continuous_neg_I_smul hcont) (star_neg_I_smul hsa) t t'

/-- At equal times, the unitary propagator reduces to the identity operator. -/
theorem unitaryPropagator_self {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (t : ℝ) :
    unitaryPropagator ham t t = 1 :=
  TauCeti.linearPropagator_self (continuous_neg_I_smul hcont) t

/-- Cocycle (composition) law for the two-parameter unitary propagator. -/
theorem unitaryPropagator_mul {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (t₃ t₂ t₁ : ℝ) :
    unitaryPropagator ham t₃ t₂ * unitaryPropagator ham t₂ t₁ = unitaryPropagator ham t₃ t₁ :=
  TauCeti.linearPropagator_mul_linearPropagator (continuous_neg_I_smul hcont) t₃ t₂ t₁

/-- Taking the adjoint of the unitary propagator reverses its time arguments. -/
theorem star_unitaryPropagator {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) (t t' : ℝ) :
    star (unitaryPropagator ham t t') = unitaryPropagator ham t' t := by
  have hu := (Unitary.mem_iff.mp (unitaryPropagator_mem_unitary hcont hsa t t')).1
  calc
    star (unitaryPropagator ham t t')
      = star (unitaryPropagator ham t t') *
          (unitaryPropagator ham t t' * unitaryPropagator ham t' t) := by
        rw [unitaryPropagator_mul hcont, unitaryPropagator_self hcont, mul_one]
    _ = (star (unitaryPropagator ham t t') * unitaryPropagator ham t t') *
          unitaryPropagator ham t' t := (mul_assoc _ _ _).symm
    _ = unitaryPropagator ham t' t := by rw [hu, one_mul]

/-- The unitary propagator preserves vector norms on `H`. -/
theorem norm_unitaryPropagator_apply {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (hsa : ∀ s, IsSelfAdjoint (ham s)) (t t' : ℝ) (v : H) :
    ‖unitaryPropagator ham t t' v‖ = ‖v‖ := by
  have hu := (Unitary.mem_iff.mp (unitaryPropagator_mem_unitary hcont hsa t t')).1
  have hinner :
      ⟪unitaryPropagator ham t t' v, unitaryPropagator ham t t' v⟫_ℂ = ⟪v, v⟫_ℂ := by
    calc
      ⟪unitaryPropagator ham t t' v, unitaryPropagator ham t t' v⟫_ℂ
        = ⟪v, (star (unitaryPropagator ham t t') * unitaryPropagator ham t t') v⟫_ℂ := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.star_eq_adjoint]
          exact (ContinuousLinearMap.adjoint_inner_right (unitaryPropagator ham t t') v
            (unitaryPropagator ham t t' v)).symm
      _ = ⟪v, v⟫_ℂ := by rw [hu]; rfl
  have hsq : ‖unitaryPropagator ham t t' v‖ ^ 2 = ‖v‖ ^ 2 := by
    calc
      ‖unitaryPropagator ham t t' v‖ ^ 2
        = (⟪unitaryPropagator ham t t' v, unitaryPropagator ham t t' v⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = (⟪v, v⟫_ℂ).re := congr_arg Complex.re hinner
      _ = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Schrödinger differential equation for `unitaryPropagator` in its first time variable. -/
theorem hasDerivAt_unitaryPropagator_left {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (t t' : ℝ) :
    HasDerivAt (fun τ ↦ unitaryPropagator ham τ t')
      ((-Complex.I) • ham t * unitaryPropagator ham t t') t :=
  TauCeti.hasDerivAt_linearPropagator_left (continuous_neg_I_smul hcont) t t'

/-- Adjoint Schrödinger equation for `unitaryPropagator` in its second time variable. -/
theorem hasDerivAt_unitaryPropagator_right {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham)
    (t t' : ℝ) :
    HasDerivAt (fun σ ↦ unitaryPropagator ham t σ)
      (-(unitaryPropagator ham t t' * ((-Complex.I) • ham t'))) t' :=
  TauCeti.hasDerivAt_linearPropagator_right (continuous_neg_I_smul hcont) t t'

/-- Heisenberg evolution preserves projective measurements. -/
theorem isProjectiveMeasurement_evolvedProj {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P) (t : ℝ) :
    QuantumInformation.IsProjectiveMeasurement (evolvedProj ham P t) := by
  set U : H →ₗ[ℂ] H := (unitaryPropagator ham 0 t).toLinearMap
  set V : H →ₗ[ℂ] H := (unitaryPropagator ham t 0).toLinearMap
  have hUV : U * V = 1 := by
    change ((unitaryPropagator ham 0 t) * (unitaryPropagator ham t 0)).toLinearMap = 1
    rw [unitaryPropagator_mul hcont, unitaryPropagator_self hcont]; rfl
  have hVU : V * U = 1 := by
    change ((unitaryPropagator ham t 0) * (unitaryPropagator ham 0 t)).toLinearMap = 1
    rw [unitaryPropagator_mul hcont, unitaryPropagator_self hcont]; rfl
  have hstarU : star U = V := by rw [← toLinearMap_star, star_unitaryPropagator hcont hsa]
  have hstarV : star V = U := by rw [← toLinearMap_star, star_unitaryPropagator hcont hsa]
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun f ↦ ⟨?_, ?_⟩, fun f g hfg ↦ ?_, ?_⟩
  · change (U * P f * V) * (U * P f * V) = U * P f * V
    calc
      (U * P f * V) * (U * P f * V) = U * P f * (V * U) * P f * V := by simp [mul_assoc]
      _ = U * (P f * P f) * V := by rw [hVU, mul_one]; simp [mul_assoc]
      _ = U * P f * V := by rw [(hP.isStarProjection f).isIdempotentElem.eq]
  · change star (U * P f * V) = U * P f * V
    rw [star_mul, star_mul, hstarV, hstarU, (hP.isStarProjection f).isSelfAdjoint.star_eq,
      mul_assoc]
  · change (U * P f * V) * (U * P g * V) = 0
    calc
      (U * P f * V) * (U * P g * V) = U * P f * (V * U) * P g * V := by simp [mul_assoc]
      _ = U * (P f * P g) * V := by rw [hVU, mul_one]; simp [mul_assoc]
      _ = 0 := by rw [hP.mul_eq_zero_of_ne hfg, mul_zero, zero_mul]
  · rw [Finsupp.sum_of_support_subset (evolvedProj ham P t) Finsupp.support_mapRange
      (fun _ T ↦ T) (fun _ _ ↦ rfl)]
    change ∑ f ∈ P.support, U * P f * V = 1
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change U * P.sum (fun _ T ↦ T) * V = 1
    rw [hP.sum_eq_one, mul_one, hUV]

end UnitaryEvolution

/-! ### Quantum bi-probabilities, diagonal probabilities, and `ℓ¹` norm -/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Multitime quantum bi-probability `Q_{t}(f⁺, f⁻)` associated with a Hamiltonian `ham`,
state `ρ`, projective measurement `P`, time tuple `t`, and trajectory outcome pair `(f⁺, f⁻)`. -/
def quantumBiProb {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P : Ω →₀ (H →ₗ[ℂ] H))
    {n : ℕ} (t : Fin n → ℝ) (fPlus fMinus : Fin n → Ω) : ℂ :=
  LinearMap.trace ℂ H
    (leftOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (fPlus j)) * ρ *
      rightOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (fMinus j)))

/-- Definitional unfolding of `quantumBiProb`. -/
theorem quantumBiProb_def {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H)
    (P : Ω →₀ (H →ₗ[ℂ] H)) {n : ℕ} (t : Fin n → ℝ) (fPlus fMinus : Fin n → Ω) :
    quantumBiProb ham ρ P t fPlus fMinus =
      LinearMap.trace ℂ H
        (leftOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (fPlus j)) * ρ *
          rightOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (fMinus j))) :=
  rfl

/-- Diagonal multitime sequential-measurement probability `P_t(f) = Q_t(f, f)`. -/
def quantumProb {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P : Ω →₀ (H →ₗ[ℂ] H))
    {n : ℕ} (t : Fin n → ℝ) (f : Fin n → Ω) : ℂ :=
  quantumBiProb ham ρ P t f f

/-- Definitional unfolding of `quantumProb`. -/
theorem quantumProb_def {Ω : Type*} (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H)
    (P : Ω →₀ (H →ₗ[ℂ] H)) {n : ℕ} (t : Fin n → ℝ) (f : Fin n → Ω) :
    quantumProb ham ρ P t f = quantumBiProb ham ρ P t f f :=
  rfl

/-- Total `ℓ¹` norm of a bi-probability kernel on `(Fin n → Ω) × (Fin n → Ω)`. -/
def biProbL1Norm {Ω : Type*} [Fintype Ω] {n : ℕ} (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) : ℝ :=
  ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, ‖B fPlus fMinus‖

/-- Definitional unfolding of `biProbL1Norm`. -/
theorem biProbL1Norm_def {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    biProbL1Norm B = ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, ‖B fPlus fMinus‖ :=
  rfl

/-- The `ℓ¹` norm of any bi-probability kernel is nonnegative. -/
theorem biProbL1Norm_nonneg {Ω : Type*} [Fintype Ω] {n : ℕ}
    (B : (Fin n → Ω) → (Fin n → Ω) → ℂ) :
    0 ≤ biProbL1Norm B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

end Definitions

/-! ### Properties of quantum bi-probabilities and diagonal probabilities -/

section QuantumBiProbProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
private lemma inner_self_nonneg_complex (x : H) : (0 : ℂ) ≤ ⟪x, x⟫_ℂ := by
  rw [Complex.nonneg_iff]
  exact ⟨by simpa using inner_self_nonneg (𝕜 := ℂ) (x := x),
    by simpa using (inner_self_im (𝕜 := ℂ) (x := x)).symm⟩

private lemma trace_mul_rankOne_mul_right (A B : H →ₗ[ℂ] H) (u : H) :
    LinearMap.trace ℂ H (A * (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) * B) =
      ⟪star B u, A u⟫_ℂ := by
  rw [LinearMap.trace_mul_comm, ← mul_assoc, QuantumInformation.trace_mul_rankOne_self]
  exact (LinearMap.adjoint_inner_left B (A u) u).symm

private lemma exists_quantumBiProb_eq_sum_inner {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) :
    ∃ (m : ℕ) (u : Fin m → H), ∀ fPlus fMinus : Fin n → Ω,
      quantumBiProb ham ρ P t fPlus fMinus =
        ∑ i : Fin m,
          ⟪leftOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (fMinus j)) (u i),
           leftOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (fPlus j)) (u i)⟫_ℂ := by
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (ρ.isPositive_toContinuousLinearMap_iff.mpr hρ.isPositive)
  have hρ_eq : ρ = ∑ i : Fin m, (InnerProductSpace.rankOne ℂ (u i) (u i) : H →ₗ[ℂ] H) := by
    simpa using congr_arg ContinuousLinearMap.toLinearMap hu
  refine ⟨m, u, fun fPlus fMinus ↦ ?_⟩
  rw [quantumBiProb_def, hρ_eq, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_mul_rankOne_mul_right, star_rightOrderedFinProd_of_isSelfAdjoint]
  intro j
  exact ((isProjectiveMeasurement_evolvedProj hcont hsa hP (t j)).isStarProjection
    (fMinus j)).isSelfAdjoint

/-- Hermitian symmetry of quantum bi-probabilities under exchanging the two trajectories. -/
theorem star_quantumBiProb {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) (fPlus fMinus : Fin n → Ω) :
    star (quantumBiProb ham ρ P t fPlus fMinus) = quantumBiProb ham ρ P t fMinus fPlus := by
  obtain ⟨m, u, hu⟩ := exists_quantumBiProb_eq_sum_inner hcont hsa hρ hP t
  rw [hu, hu, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_conj_symm _ _

/-- Normalization of quantum bi-probabilities: summing over all trajectory pairs equals `1`. -/
theorem quantumBiProb_sum_eq_one {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) :
    ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, quantumBiProb ham ρ P t fPlus fMinus = 1 := by
  have hsum : ∀ j : Fin n, ∑ a : Ω, evolvedProj ham P (t j) a = 1 := fun j ↦
    (isProjectiveMeasurement_evolvedProj hcont hsa hP (t j)).sum_univ_eq_one
  simp_rw [quantumBiProb_def, ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_leftOrderedFinProd_pi, sum_rightOrderedFinProd_pi]
  simp_rw [hsum, leftOrderedFinProd_one, rightOrderedFinProd_one, one_mul, mul_one]
  exact hρ.trace_eq_one

/-- Causality of quantum bi-probabilities: if the final-time outcomes differ, the bi-probability
vanishes. -/
theorem quantumBiProb_causality {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (fPlus fMinus : Fin (n + 1) → Ω)
    (hne : fPlus (Fin.last n) ≠ fMinus (Fin.last n)) :
    quantumBiProb ham ρ P t fPlus fMinus = 0 := by
  rw [quantumBiProb_def, leftOrderedFinProd_succ, rightOrderedFinProd_succ]
  set pPlus := evolvedProj ham P (t (Fin.last n)) (fPlus (Fin.last n))
  set pMinus := evolvedProj ham P (t (Fin.last n)) (fMinus (Fin.last n))
  set L' := leftOrderedFinProd ((fun j ↦ evolvedProj ham P (t j) (fPlus j)) ∘ Fin.castSucc)
  set R' := rightOrderedFinProd ((fun j ↦ evolvedProj ham P (t j) (fMinus j)) ∘ Fin.castSucc)
  have horth : pMinus * pPlus = 0 :=
    (isProjectiveMeasurement_evolvedProj hcont hsa hP (t (Fin.last n))).mul_eq_zero_of_ne hne.symm
  calc
    LinearMap.trace ℂ H (pPlus * L' * ρ * (R' * pMinus))
      = LinearMap.trace ℂ H (pPlus * (L' * ρ * R' * pMinus)) := by simp [mul_assoc]
    _ = LinearMap.trace ℂ H (L' * ρ * R' * (pMinus * pPlus)) := by
        rw [LinearMap.trace_mul_comm]; simp [mul_assoc]
    _ = 0 := by rw [horth, mul_zero, map_zero]

/-- Kronecker-delta form of causality for quantum bi-probabilities. -/
theorem quantumBiProb_eq_ite_last {Ω : Type*} [DecidableEq Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (fPlus fMinus : Fin (n + 1) → Ω) :
    quantumBiProb ham ρ P t fPlus fMinus =
      if fPlus (Fin.last n) = fMinus (Fin.last n) then
        quantumBiProb ham ρ P t fPlus fMinus
      else 0 := by
  split_ifs with h
  · rfl
  · exact quantumBiProb_causality hcont hsa ρ hP t fPlus fMinus h

/-- Positive semidefiniteness of the quantum bi-probability kernel. -/
theorem quantumBiProb_posSemidef {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) (Z : (Fin n → Ω) → ℂ) :
    0 ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
      Z fPlus * quantumBiProb ham ρ P t fPlus fMinus * star (Z fMinus) := by
  obtain ⟨m, u, hu⟩ := exists_quantumBiProb_eq_sum_inner hcont hsa hρ hP t
  let L : (Fin n → Ω) → (H →ₗ[ℂ] H) :=
    fun f ↦ leftOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (f j))
  have hrew :
      ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
        Z fPlus * quantumBiProb ham ρ P t fPlus fMinus * star (Z fMinus) =
      ∑ i : Fin m,
        ⟪∑ fMinus : Fin n → Ω, Z fMinus • L fMinus (u i),
         ∑ fPlus : Fin n → Ω, Z fPlus • L fPlus (u i)⟫_ℂ := by
    calc
      ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
          Z fPlus * quantumBiProb ham ρ P t fPlus fMinus * star (Z fMinus)
        = ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω, ∑ i : Fin m,
            Z fPlus * ⟪L fMinus (u i), L fPlus (u i)⟫_ℂ * star (Z fMinus) := by
          refine Finset.sum_congr rfl fun fPlus _ ↦ Finset.sum_congr rfl fun fMinus _ ↦ ?_
          rw [hu fPlus fMinus, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ fMinus : Fin n → Ω, ∑ fPlus : Fin n → Ω,
            (starRingEnd ℂ) (Z fMinus) * (Z fPlus * ⟪L fMinus (u i), L fPlus (u i)⟫_ℂ) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext fMinus; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun fMinus _ ↦
            Finset.sum_congr rfl fun fPlus _ ↦ ?_
          rw [← Complex.star_def]
          ring
      _ = ∑ i : Fin m,
            ⟪∑ fMinus : Fin n → Ω, Z fMinus • L fMinus (u i),
             ∑ fPlus : Fin n → Ω, Z fPlus • L fPlus (u i)⟫_ℂ := by
          simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [hrew]
  exact Finset.sum_nonneg fun i _ ↦ inner_self_nonneg_complex _

/-- Bi-consistency of quantum bi-probabilities: marginalizing both trajectory coordinates at time
index `j` removes time `t j`. -/
theorem quantumBiProb_biConsistent {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (fPlus fMinus : Fin n → Ω) :
    ∑ a : Ω, ∑ b : Ω,
        quantumBiProb ham ρ P t (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus) =
      quantumBiProb ham ρ P (t ∘ j.succAbove) fPlus fMinus := by
  let APlus : Fin (n + 1) → (H →ₗ[ℂ] H) :=
    Fin.insertNth (α := fun _ ↦ H →ₗ[ℂ] H) j 1
      (fun k ↦ evolvedProj ham P (t (j.succAbove k)) (fPlus k))
  let AMinus : Fin (n + 1) → (H →ₗ[ℂ] H) :=
    Fin.insertNth (α := fun _ ↦ H →ₗ[ℂ] H) j 1
      (fun k ↦ evolvedProj ham P (t (j.succAbove k)) (fMinus k))
  have hPlus : ∀ a : Ω,
      (fun k ↦ evolvedProj ham P (t k) ((Fin.insertNth j a fPlus : Fin (n + 1) → Ω) k)) =
        Function.update APlus j (evolvedProj ham P (t j) a) := fun a ↦ by
    funext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp
    · intro i; simp [APlus, Fin.succAbove_ne]
  have hMinus : ∀ b : Ω,
      (fun k ↦ evolvedProj ham P (t k) ((Fin.insertNth j b fMinus : Fin (n + 1) → Ω) k)) =
        Function.update AMinus j (evolvedProj ham P (t j) b) := fun b ↦ by
    funext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp
    · intro i; simp [AMinus, Fin.succAbove_ne]
  have hsum : ∑ a : Ω, evolvedProj ham P (t j) a = 1 :=
    (isProjectiveMeasurement_evolvedProj hcont hsa hP (t j)).sum_univ_eq_one
  simp_rw [quantumBiProb_def, hPlus, hMinus, ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_leftOrderedFinProd_update, sum_rightOrderedFinProd_update, hsum,
    leftOrderedFinProd_update_one, rightOrderedFinProd_update_one]
  congr 2
  · congr 1
    exact congr_arg leftOrderedFinProd (funext fun k ↦ by simp [APlus])
  · exact congr_arg rightOrderedFinProd (funext fun k ↦ by simp [AMinus])

/-- Diagonal quantum probabilities are nonnegative in the complex real-line order. -/
theorem quantumProb_nonneg {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) (f : Fin n → Ω) :
    0 ≤ quantumProb ham ρ P t f := by
  obtain ⟨m, u, hu⟩ := exists_quantumBiProb_eq_sum_inner hcont hsa hρ hP t
  rw [quantumProb_def, hu]
  exact Finset.sum_nonneg fun i _ ↦ inner_self_nonneg_complex _

/-- Real parts of diagonal quantum probabilities are nonnegative. -/
theorem quantumProb_re_nonneg {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) (f : Fin n → Ω) :
    0 ≤ (quantumProb ham ρ P t f).re :=
  (Complex.nonneg_iff.mp (quantumProb_nonneg hcont hsa hρ hP t f)).1

/-- Imaginary parts of diagonal quantum probabilities vanish. -/
theorem quantumProb_im_eq_zero {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) (f : Fin n → Ω) :
    (quantumProb ham ρ P t f).im = 0 :=
  (Complex.nonneg_iff.mp (quantumProb_nonneg hcont hsa hρ hP t f)).2.symm

/-- Causality of diagonal quantum measurements: summing over the final outcome recovers the
preceding marginal probability. -/
theorem quantumProb_sum_last {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (f : Fin n → Ω) :
    ∑ a : Ω, quantumProb ham ρ P t (Fin.snoc f a) = quantumProb ham ρ P (t ∘ Fin.castSucc) f := by
  have hbc := quantumBiProb_biConsistent hcont hsa ρ hP t (Fin.last n) f f
  rw [Fin.succAbove_last] at hbc
  rw [quantumProb_def, ← hbc]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  symm
  rw [Finset.sum_eq_single a]
  · simp [quantumProb_def]
  · intro b _ hba
    apply quantumBiProb_causality hcont hsa ρ hP
    simpa using hba.symm
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Normalization of diagonal quantum probabilities: summing over all outcome tuples equals `1`. -/
theorem quantumProb_sum_eq_one {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) :
    ∑ f : Fin n → Ω, quantumProb ham ρ P t f = 1 := by
  induction n with
  | zero => simp [quantumProb_def, quantumBiProb_def, hρ.trace_eq_one]
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Ω))
      (fun p ↦ quantumProb ham ρ P t (Fin.snoc p.2 p.1))
      (fun f ↦ quantumProb ham ρ P t f) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [quantumProb_sum_last hcont hsa ρ hP t]
    exact ih (t ∘ Fin.castSucc)

/-- Cauchy–Schwarz bound for quantum bi-probabilities in terms of their diagonal probabilities. -/
theorem norm_quantumBiProb_le_sqrt_mul_sqrt {Ω : Type*} {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) (fPlus fMinus : Fin n → Ω) :
    ‖quantumBiProb ham ρ P t fPlus fMinus‖ ≤
      Real.sqrt (quantumProb ham ρ P t fPlus).re * Real.sqrt (quantumProb ham ρ P t fMinus).re := by
  obtain ⟨m, u, hu⟩ := exists_quantumBiProb_eq_sum_inner hcont hsa hρ hP t
  let L : (Fin n → Ω) → (H →ₗ[ℂ] H) :=
    fun f ↦ leftOrderedFinProd (fun j ↦ evolvedProj ham P (t j) (f j))
  have hdiag : ∀ f : Fin n → Ω, (quantumProb ham ρ P t f).re = ∑ i : Fin m, ‖L f (u i)‖ ^ 2 := by
    intro f
    rw [quantumProb_def, hu f f, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [L] using inner_self_eq_norm_sq (𝕜 := ℂ) (L f (u i))
  have hstep1 :
      ‖quantumBiProb ham ρ P t fPlus fMinus‖ ≤
        ∑ i : Fin m, ‖L fMinus (u i)‖ * ‖L fPlus (u i)‖ := by
    rw [hu fPlus fMinus]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i ↦ ‖L fMinus (u i)‖) (fun i ↦ ‖L fPlus (u i)‖)
  have hstep2 :
      ∑ i : Fin m, ‖L fMinus (u i)‖ * ‖L fPlus (u i)‖ ≤
        Real.sqrt (∑ i : Fin m, ‖L fMinus (u i)‖ ^ 2) *
          Real.sqrt (∑ i : Fin m, ‖L fPlus (u i)‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  calc
    ‖quantumBiProb ham ρ P t fPlus fMinus‖
      ≤ Real.sqrt (∑ i : Fin m, ‖L fMinus (u i)‖ ^ 2) *
          Real.sqrt (∑ i : Fin m, ‖L fPlus (u i)‖ ^ 2) := hstep1.trans hstep2
    _ = Real.sqrt (quantumProb ham ρ P t fPlus).re *
          Real.sqrt (quantumProb ham ρ P t fMinus).re := by
        rw [hdiag fPlus, hdiag fMinus, mul_comm]

/-- Measurement inconsistency identity: the failure of classical Kolmogorov marginal consistency at
time index `j` equals the sum of off-diagonal bi-probabilities at that time. -/
theorem quantumProb_inconsistency {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (f : Fin n → Ω) :
    quantumProb ham ρ P (t ∘ j.succAbove) f -
        ∑ a : Ω, quantumProb ham ρ P t (Fin.insertNth j a f) =
      ∑ p ∈ Finset.univ.filter (fun p : Ω × Ω ↦ p.1 ≠ p.2),
        quantumBiProb ham ρ P t (Fin.insertNth j p.1 f) (Fin.insertNth j p.2 f) := by
  have hbc :
      quantumProb ham ρ P (t ∘ j.succAbove) f =
        ∑ p : Ω × Ω,
          quantumBiProb ham ρ P t (Fin.insertNth j p.1 f) (Fin.insertNth j p.2 f) := by
    rw [quantumProb_def, ← quantumBiProb_biConsistent hcont hsa ρ hP t j f f,
      Fintype.sum_prod_type]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Ω × Ω))
    (fun p : Ω × Ω ↦ p.1 = p.2)
    (fun p ↦ quantumBiProb ham ρ P t (Fin.insertNth j p.1 f) (Fin.insertNth j p.2 f))).symm
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : Ω × Ω ↦ p.1 = p.2),
          quantumBiProb ham ρ P t (Fin.insertNth j p.1 f) (Fin.insertNth j p.2 f) =
        ∑ a : Ω, quantumProb ham ρ P t (Fin.insertNth j a f) := by
    refine Finset.sum_nbij (fun p ↦ p.1) (fun p _ ↦ Finset.mem_univ p.1) ?_ ?_ ?_
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Prod.ext hpq (hp.symm.trans (hpq.trans hq))
    · intro a _
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp, quantumProb_def]
  rw [hbc, hsplit, hdiag, add_sub_cancel_left]

/-- Non-uniform `ℓ¹` bound for quantum bi-probabilities in terms of the squared sum of square roots
of diagonal probabilities and the outcome-space cardinality power `|Ω|^n`. -/
theorem biProbL1Norm_quantumBiProb_le_card_pow {Ω : Type*} [Fintype Ω] {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} (t : Fin n → ℝ) :
    biProbL1Norm (quantumBiProb ham ρ P t) ≤
        (∑ f : Fin n → Ω, Real.sqrt (quantumProb ham ρ P t f).re) ^ 2 ∧
      (∑ f : Fin n → Ω, Real.sqrt (quantumProb ham ρ P t f).re) ^ 2 ≤
        (Fintype.card Ω : ℝ) ^ n := by
  constructor
  · calc
      biProbL1Norm (quantumBiProb ham ρ P t)
        = ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
            ‖quantumBiProb ham ρ P t fPlus fMinus‖ := rfl
      _ ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
            Real.sqrt (quantumProb ham ρ P t fPlus).re *
              Real.sqrt (quantumProb ham ρ P t fMinus).re :=
          Finset.sum_le_sum fun fPlus _ ↦ Finset.sum_le_sum fun fMinus _ ↦
            norm_quantumBiProb_le_sqrt_mul_sqrt hcont hsa hρ hP t fPlus fMinus
      _ = (∑ f : Fin n → Ω, Real.sqrt (quantumProb ham ρ P t f).re) ^ 2 := by
          rw [← Finset.sum_mul_sum, sq]
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Ω))
      (fun _ ↦ (1 : ℝ)) (fun f ↦ Real.sqrt (quantumProb ham ρ P t f).re)
    have hsum_re :
        ∑ f : Fin n → Ω, (Real.sqrt (quantumProb ham ρ P t f).re) ^ 2 = 1 := by
      calc
        ∑ f : Fin n → Ω, (Real.sqrt (quantumProb ham ρ P t f).re) ^ 2
          = ∑ f : Fin n → Ω, (quantumProb ham ρ P t f).re :=
            Finset.sum_congr rfl fun f _ ↦
              Real.sq_sqrt (quantumProb_re_nonneg hcont hsa hρ hP t f)
        _ = (∑ f : Fin n → Ω, quantumProb ham ρ P t f).re := (Complex.re_sum _ _).symm
        _ = 1 := by rw [quantumProb_sum_eq_one hcont hsa hρ hP t]; rfl
    simpa [hsum_re, Fintype.card_fun, Fintype.card_fin] using hcs

end QuantumBiProbProperties

/-! ### Time mesh refinement and `ℓ¹` norm monotonicity -/

section TimeMeshRefinement

/-- An ordered time tuple `τ` refines an ordered time tuple `t` if `t` embeds order-preservingly
into `τ` while preserving the final time point. -/
def IsTimeMeshRefinement {I : Type*} [LinearOrder I] {n N : ℕ}
    (t : Fin (n + 1) ↪o I) (τ : Fin (N + 1) ↪o I) : Prop :=
  ∃ ι : Fin (n + 1) ↪o Fin (N + 1), ι (Fin.last n) = Fin.last N ∧ ∀ j, τ (ι j) = t j

/-- Unfolding characterization of `IsTimeMeshRefinement`. -/
@[simp, grind =] lemma isTimeMeshRefinement_iff {I : Type*} [LinearOrder I] {n N : ℕ}
    (t : Fin (n + 1) ↪o I) (τ : Fin (N + 1) ↪o I) :
    IsTimeMeshRefinement t τ ↔
      ∃ ι : Fin (n + 1) ↪o Fin (N + 1), ι (Fin.last n) = Fin.last N ∧ ∀ j, τ (ι j) = t j :=
  Iff.rfl

/-- Single-step `ℓ¹` norm monotonicity under bi-consistency at coordinate `j`. -/
theorem biProbL1Norm_le_of_biConsistent_step {Ω : Type*} [Fintype Ω] {n : ℕ}
    {B₁ : (Fin n → Ω) → (Fin n → Ω) → ℂ}
    {B₂ : (Fin (n + 1) → Ω) → (Fin (n + 1) → Ω) → ℂ}
    (j : Fin (n + 1))
    (hbc : ∀ fPlus fMinus,
      ∑ a : Ω, ∑ b : Ω, B₂ (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus) =
        B₁ fPlus fMinus) :
    biProbL1Norm B₁ ≤ biProbL1Norm B₂ := by
  have hreindex : ∀ G : (Fin (n + 1) → Ω) → ℝ,
      ∑ f : Fin n → Ω, ∑ a : Ω, G (Fin.insertNth j a f) = ∑ g : Fin (n + 1) → Ω, G g := fun G ↦ by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type
      (f := fun p : Ω × (Fin n → Ω) ↦ G (Fin.insertNth j p.1 p.2))]
    exact Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Ω) j)
      (fun p ↦ G (Fin.insertNth j p.1 p.2)) G (fun _ ↦ rfl)
  calc
    biProbL1Norm B₁
      = ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
          ‖∑ a : Ω, ∑ b : Ω, B₂ (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus)‖ := by
        simp_rw [biProbL1Norm_def, hbc]
    _ ≤ ∑ fPlus : Fin n → Ω, ∑ fMinus : Fin n → Ω,
          ∑ a : Ω, ∑ b : Ω, ‖B₂ (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus)‖ :=
        Finset.sum_le_sum fun fPlus _ ↦ Finset.sum_le_sum fun fMinus _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ = ∑ fPlus : Fin n → Ω, ∑ a : Ω,
          ∑ fMinus : Fin n → Ω, ∑ b : Ω,
            ‖B₂ (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus)‖ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ fPlus : Fin n → Ω, ∑ a : Ω, ∑ gMinus : Fin (n + 1) → Ω,
          ‖B₂ (Fin.insertNth j a fPlus) gMinus‖ :=
        Finset.sum_congr rfl fun fPlus _ ↦ Finset.sum_congr rfl fun a _ ↦
          hreindex (fun gMinus ↦ ‖B₂ (Fin.insertNth j a fPlus) gMinus‖)
    _ = biProbL1Norm B₂ :=
        hreindex (fun gPlus ↦ ∑ gMinus : Fin (n + 1) → Ω, ‖B₂ gPlus gMinus‖)

private lemma orderEmbedding_fin_self_eq_id {m : ℕ} (ι : Fin m ↪o Fin m) (i : Fin m) :
    ι i = i := by
  have hle : ∀ k : ℕ, (hk : k < m) → k ≤ (ι ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hlt : (ι ⟨k, hk'⟩).val < (ι ⟨k + 1, hk⟩).val :=
        ι.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)
  have hbij : Function.Bijective ι := Finite.injective_iff_bijective.mp ι.injective
  have hsum : ∑ x : Fin m, (ι x).val = ∑ x : Fin m, x.val :=
    Fintype.sum_bijective ι hbij _ _ (fun _ ↦ rfl)
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun x _ ↦ hle x.val x.isLt)).mp hsum.symm
  exact Fin.ext (heq i (Finset.mem_univ i)).symm

/-- General sub-tuple `ℓ¹` norm monotonicity for any bi-consistent family of kernels. -/
theorem biProbL1Norm_le_of_orderEmbedding_of_biConsistent {α Ω : Type*} [Fintype Ω]
    (B : ∀ {m : ℕ}, (Fin m → α) → (Fin m → Ω) → (Fin m → Ω) → ℂ)
    (hbc : ∀ {m : ℕ} (u : Fin (m + 1) → α) (j : Fin (m + 1)) (fPlus fMinus : Fin m → Ω),
      ∑ a : Ω, ∑ b : Ω, B u (Fin.insertNth j a fPlus) (Fin.insertNth j b fMinus) =
        B (u ∘ j.succAbove) fPlus fMinus)
    {n N : ℕ} {t : Fin n → α} {τ : Fin N → α}
    (ι : Fin n ↪o Fin N) (hτ : ∀ j, τ (ι j) = t j) :
    biProbL1Norm (B t) ≤ biProbL1Norm (B τ) := by
  induction N generalizing n with
  | zero =>
    have hn : n = 0 := by
      have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin 0) :=
        Fintype.card_le_of_injective ι ι.injective
      simpa using hle
    subst hn
    rw [Subsingleton.elim t τ]
  | succ N ih =>
    by_cases hsurj : Function.Surjective ι
    · have hn : n = N + 1 := by
        simpa using Fintype.card_of_bijective (⟨ι.injective, hsurj⟩ : Function.Bijective ι)
      subst hn
      have ht : t = τ := funext fun i ↦ by rw [← hτ i, orderEmbedding_fin_self_eq_id ι i]
      rw [ht]
    · simp only [Function.Surjective, not_forall, not_exists] at hsurj
      obtain ⟨j, hj⟩ := hsurj
      choose f hf using fun i : Fin n ↦ Fin.exists_succAbove_eq (hj i)
      let ι' : Fin n ↪o Fin N :=
        OrderEmbedding.ofMapLEIff f fun a b ↦ by
          rw [← Fin.succAbove_le_succAbove_iff (p := j), hf a, hf b, ι.le_iff_le]
      have hτ' : ∀ i : Fin n, (τ ∘ j.succAbove) (ι' i) = t i := fun i ↦ by
        change τ (j.succAbove (f i)) = t i
        rw [hf i, hτ i]
      exact (ih ι' hτ').trans (biProbL1Norm_le_of_biConsistent_step j (hbc τ j))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Sub-tuple monotonicity of the `ℓ¹` norm of quantum bi-probabilities along any order embedding
of time indices. -/
theorem biProbL1Norm_le_of_orderEmbedding {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n N : ℕ} {t : Fin n → ℝ} {τ : Fin N → ℝ}
    (ι : Fin n ↪o Fin N) (hτ : ∀ j, τ (ι j) = t j) :
    biProbL1Norm (quantumBiProb ham ρ P t) ≤ biProbL1Norm (quantumBiProb ham ρ P τ) :=
  biProbL1Norm_le_of_orderEmbedding_of_biConsistent
    (fun u ↦ quantumBiProb ham ρ P u)
    (fun u j fPlus fMinus ↦ quantumBiProb_biConsistent hcont hsa ρ hP u j fPlus fMinus)
    ι hτ

/-- Monotonicity of the `ℓ¹` norm of quantum bi-probabilities under time mesh refinement. -/
theorem biProbL1Norm_le_of_isTimeMeshRefinement {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n N : ℕ} {t : Fin (n + 1) ↪o ℝ} {τ : Fin (N + 1) ↪o ℝ}
    (href : IsTimeMeshRefinement t τ) :
    biProbL1Norm (quantumBiProb ham ρ P t) ≤ biProbL1Norm (quantumBiProb ham ρ P τ) := by
  obtain ⟨ι, _, hτ⟩ := href
  exact biProbL1Norm_le_of_orderEmbedding hcont hsa ρ hP ι hτ

end TimeMeshRefinement

end Papers.arxiv_2402_01218
