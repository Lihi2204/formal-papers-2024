module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v2),
   https://arxiv.org/abs/2407.19536v2, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Topology.Algebra.Module.Trace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Quantum Channels, Phase-Covariance No-Go, and Trace Norms

This module formalizes the foundational definitions, counterexample, trace-norm structure, and
composition lemma for quantum channels in Section 4.2 of the paper, using standard Lean axioms:
1. Completely positive conjugation superoperators `superop A : ρ ↦ A ∘L ρ ∘L A†` and finite
   linear-combination combinators for completely positive maps.
2. Positive-preserving and trace-preserving linear maps, and the `QuantumChannel` structure
   (Definition 5 / `df:4`).
3. The explicit phase-covariance no-go counterexample on `EuclideanSpace ℂ (Fin 3)` refuting the
   naive covariance relation `(4.11)` (lines 2104-2106) for channel reduction.
4. The positive trace norm `posTraceNorm` on `0 ≤ ρ` and induced superoperator trace norm
   `opTraceNorm` (Definition 6 / `df:6`), norm equivalence with the operator norm, polarization
   into rank-one positive operators, and series convergence control lemmas.
5. Channel sums `quantumChannel_sum_comp` (Lemma 4 / `lm:4`).

## Source correspondence

* `paper.v2.tex` Section 4.2 (`sec:2.b` quantum channels setup, lines 2073-2336):
  Definition 5 (`df:4`, lines 2073-2086), superoperator notation (lines 2093-2100),
  phase-covariance obstruction `(4.11)` (lines 2104-2120), Definition 6 (`df:6`,
  lines 2290-2309), and Lemma 4 (`lm:4`, lines 2311-2335), `arXiv:2407.19536v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped CStarAlgebra ComplexOrder InnerProductSpace

section Combinators

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma cstarMatrix_map_add_nonneg {f g : A →ₗ[ℂ] B} {k : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) A} (hf : 0 ≤ M.map f) (hg : 0 ≤ M.map g) :
    0 ≤ M.map (f + g) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hf hg ⊢; intro x
  have hsplit : (∑ i : Fin k, ∑ j : Fin k, star (x i) * (M.map (f + g)) i j * x j) =
      (∑ i : Fin k, ∑ j : Fin k, star (x i) * (M.map f) i j * x j) +
        (∑ i : Fin k, ∑ j : Fin k, star (x i) * (M.map g) i j * x j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change star (x i) * (f (M i j) + g (M i j)) * x j =
      star (x i) * f (M i j) * x j + star (x i) * g (M i j) * x j
    rw [mul_add, add_mul]
  rw [hsplit]; exact add_nonneg (hf x) (hg x)

/-- Sum of two completely positive maps `A →CP B`. -/
noncomputable def addCP (Φ Ψ : A →CP B) : A →CP B where
  toLinearMap := Φ.toLinearMap + Ψ.toLinearMap
  map_cstarMatrix_nonneg' _ M hM := cstarMatrix_map_add_nonneg
    (Φ.map_cstarMatrix_nonneg' _ M hM) (Ψ.map_cstarMatrix_nonneg' _ M hM)

theorem addCP_toLinearMap (Φ Ψ : A →CP B) :
    (addCP Φ Ψ).toLinearMap = Φ.toLinearMap + Ψ.toLinearMap := by rfl
@[simp] theorem addCP_apply (Φ Ψ : A →CP B) (a : A) : addCP Φ Ψ a = Φ a + Ψ a := by rfl
theorem comp_addCP (Ξ : B →CP C) (Φ Ψ : A →CP B) :
    Ξ.comp (addCP Φ Ψ) = addCP (Ξ.comp Φ) (Ξ.comp Ψ) := by ext a; simp
theorem addCP_comp (Φ Ψ : B →CP C) (Ξ : A →CP B) :
    (addCP Φ Ψ).comp Ξ = addCP (Φ.comp Ξ) (Ψ.comp Ξ) := by ext a; simp

/-- Nonnegative real scalar multiple of a completely positive map `A →CP B`. -/
noncomputable def smulRealCP {c : ℝ} (hc : 0 ≤ c) (Φ : A →CP B) : A →CP B where
  toLinearMap := (c : ℂ) • Φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hΦ := Φ.map_cstarMatrix_nonneg' k M hM
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hΦ ⊢; intro x
    have hsum : (∑ i : Fin k, ∑ j : Fin k,
          star (x i) * (M.map ((c : ℂ) • Φ.toLinearMap)) i j * x j) =
        ∑ i : Fin k, ∑ j : Fin k,
          star ((√c : ℂ) • x i) * (M.map Φ) i j * ((√c : ℂ) • x j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change star (x i) * ((c : ℂ) • Φ (M i j)) * x j =
        star ((√c : ℂ) • x i) * Φ (M i j) * ((√c : ℂ) • x j)
      simp only [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
        mul_smul_comm, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
    rw [hsum]; exact hΦ fun i => (√c : ℂ) • x i

theorem smulRealCP_toLinearMap {c : ℝ} (hc : 0 ≤ c) (Φ : A →CP B) :
    (smulRealCP hc Φ).toLinearMap = (c : ℂ) • Φ.toLinearMap := by rfl
@[simp] theorem smulRealCP_apply {c : ℝ} (hc : 0 ≤ c) (Φ : A →CP B) (a : A) :
    smulRealCP hc Φ a = (c : ℂ) • Φ a := by rfl

/-- Finite sum of completely positive maps `A →CP B`. -/
noncomputable def sumCP {ι : Type*} (s : Finset ι) (Φ : ι → A →CP B) : A →CP B where
  toLinearMap := ∑ i ∈ s, (Φ i).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, show M.map (0 : A →ₗ[ℂ] B) = 0 by ext i j; simp]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact cstarMatrix_map_add_nonneg ((Φ a).map_cstarMatrix_nonneg' k M hM) ih

theorem sumCP_toLinearMap {ι : Type*} (s : Finset ι) (Φ : ι → A →CP B) :
    (sumCP s Φ).toLinearMap = ∑ i ∈ s, (Φ i).toLinearMap := by rfl
@[simp] theorem sumCP_apply {ι : Type*} (s : Finset ι) (Φ : ι → A →CP B) (a : A) :
    sumCP s Φ a = ∑ i ∈ s, Φ i a := by
  change (∑ i ∈ s, (Φ i).toLinearMap) a = ∑ i ∈ s, Φ i a; simp only [LinearMap.sum_apply]; rfl
theorem comp_sumCP {ι : Type*} (s : Finset ι) (Ξ : B →CP C) (Φ : ι → A →CP B) :
    Ξ.comp (sumCP s Φ) = sumCP s (fun i => Ξ.comp (Φ i)) := by ext a; simp [map_sum]
theorem sumCP_comp {ι : Type*} (s : Finset ι) (Φ : ι → B →CP C) (Ξ : A →CP B) :
    (sumCP s Φ).comp Ξ = sumCP s (fun i => (Φ i).comp Ξ) := by ext a; simp

end Combinators

section Superoperator

variable {H F G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The conjugation superoperator `superop A : ρ ↦ A ∘L ρ ∘L A†` as a completely positive map. -/
noncomputable def superop (A : H →L[ℂ] F) : (H →L[ℂ] H) →CP (F →L[ℂ] F) :=
  CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) A.adjoint

theorem superop_def (A : H →L[ℂ] F) : superop A =
    CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) A.adjoint := by rfl
@[simp] theorem superop_apply (A : H →L[ℂ] F) (ρ : H →L[ℂ] H) :
    superop A ρ = A ∘L ρ ∘L A.adjoint := by
  rw [superop_def, CStarAlgebra.compressionCP_apply]; simp
@[simp] theorem superop_id :
    superop (ContinuousLinearMap.id ℂ H) = CompletelyPositiveMap.id (H →L[ℂ] H) := by
  ext ρ x; simp [← ContinuousLinearMap.one_def, ← ContinuousLinearMap.star_eq_adjoint]
@[simp] theorem superop_zero : superop (0 : H →L[ℂ] F) = 0 := by ext ρ; simp

theorem superop_comp (A : F →L[ℂ] G) (B : H →L[ℂ] F) :
    superop (A ∘L B) = (superop A).comp (superop B) := by
  ext ρ; simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

theorem superop_smul_circle {ω : ℂ} (hω : ‖ω‖ = 1) (A : H →L[ℂ] F) :
    superop (ω • A) = superop A := by
  have hmul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; norm_num
  ext ρ x
  simp only [superop_apply, ContinuousLinearMap.comp_apply,
    map_smulₛₗ ContinuousLinearMap.adjoint ω A, smul_apply, map_smul, smul_smul]
  rw [← Complex.star_def, mul_comm (star ω) ω, hmul, one_smul]
theorem superop_rankOne (A : H →L[ℂ] F) (x y : H) :
    superop A (InnerProductSpace.rankOne ℂ x y) = InnerProductSpace.rankOne ℂ (A x) (A y) := by
  ext z; simp [ContinuousLinearMap.adjoint_inner_right]

end Superoperator

section Positivity

private lemma nonneg_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {c : ℝ} (hc : 0 ≤ c) {σ : E →L[ℂ] E} (hσ : 0 ≤ σ) : 0 ≤ (c : ℂ) • σ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (((ContinuousLinearMap.nonneg_iff_isPositive).mp hσ).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr hc))

variable {H F G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A linear map between operator spaces is positive-preserving (`0 ≤ ρ → 0 ≤ Φ ρ`). -/
def IsPositivePreserving (Φ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)) : Prop :=
  ∀ ⦃ρ : H →L[ℂ] H⦄, 0 ≤ ρ → 0 ≤ Φ ρ

theorem isPositivePreserving_def (Φ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)) :
    IsPositivePreserving Φ = ∀ ⦃ρ : H →L[ℂ] H⦄, 0 ≤ ρ → 0 ≤ Φ ρ := by rfl
theorem isPositivePreserving_iff {Φ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} :
    IsPositivePreserving Φ ↔ ∀ ⦃ρ : H →L[ℂ] H⦄, 0 ≤ ρ → 0 ≤ Φ ρ := Iff.rfl
theorem isPositivePreserving_id :
    IsPositivePreserving (LinearMap.id : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) := fun _ h => h
theorem IsPositivePreserving.comp {S : (F →L[ℂ] F) →ₗ[ℂ] (G →L[ℂ] G)}
    {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (hS : IsPositivePreserving S)
    (hT : IsPositivePreserving T) : IsPositivePreserving (S.comp T) := fun _ hρ => hS (hT hρ)
theorem IsPositivePreserving.add {T₁ T₂ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)}
    (h₁ : IsPositivePreserving T₁) (h₂ : IsPositivePreserving T₂) :
    IsPositivePreserving (T₁ + T₂) := fun _ hρ => add_nonneg (h₁ hρ) (h₂ hρ)
theorem IsPositivePreserving.smul_nonneg {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)}
    (hT : IsPositivePreserving T) {c : ℝ} (hc : 0 ≤ c) : IsPositivePreserving ((c : ℂ) • T) :=
  fun _ hρ => by rw [LinearMap.smul_apply]; exact nonneg_smul_real hc (hT hρ)
theorem IsPositivePreserving.sum {ι : Type*} (s : Finset ι)
    {T : ι → (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (hT : ∀ i ∈ s, IsPositivePreserving (T i)) :
    IsPositivePreserving (∑ i ∈ s, T i) := fun _ hρ => by
  rw [LinearMap.sum_apply]; exact Finset.sum_nonneg fun i hi => hT i hi hρ
theorem IsPositivePreserving.pow {T : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)}
    (hT : IsPositivePreserving T) (n : ℕ) : IsPositivePreserving (T ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isPositivePreserving_id
  | succ _ ih => rw [pow_succ', Module.End.mul_eq_comp]; exact hT.comp ih
theorem isPositivePreserving_of_cp [CompleteSpace H] [CompleteSpace F]
    (Φ : (H →L[ℂ] H) →CP (F →L[ℂ] F)) : IsPositivePreserving Φ.toLinearMap :=
  fun _ hρ => map_nonneg Φ hρ

end Positivity

section TracePreserving

variable {H F G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- A linear map between finite-dimensional operator spaces is trace-preserving when
`Tr_F (Φ ρ) = Tr_H ρ` for every `ρ`. -/
def IsTracePreserving (Φ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)) : Prop :=
  ∀ ρ : H →L[ℂ] H, TauCeti.traceCLM ℂ F (Φ ρ) = TauCeti.traceCLM ℂ H ρ

theorem isTracePreserving_def (Φ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)) : IsTracePreserving Φ =
    (∀ ρ : H →L[ℂ] H, TauCeti.traceCLM ℂ F (Φ ρ) = TauCeti.traceCLM ℂ H ρ) := by rfl
theorem isTracePreserving_iff {Φ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} : IsTracePreserving Φ ↔
    ∀ ρ : H →L[ℂ] H, TauCeti.traceCLM ℂ F (Φ ρ) = TauCeti.traceCLM ℂ H ρ := Iff.rfl
theorem isTracePreserving_id :
    IsTracePreserving (LinearMap.id : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) := fun _ => rfl
theorem IsTracePreserving.comp {S : (F →L[ℂ] F) →ₗ[ℂ] (G →L[ℂ] G)}
    {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (hS : IsTracePreserving S)
    (hT : IsTracePreserving T) : IsTracePreserving (S.comp T) := fun ρ => by
  rw [LinearMap.comp_apply, hS, hT]

theorem superop_isTracePreserving_of_isometry [CompleteSpace H] [CompleteSpace F]
    (U : H →ₗᵢ[ℂ] F) : IsTracePreserving (superop U.toContinuousLinearMap).toLinearMap := by
  intro ρ
  change TauCeti.traceCLM ℂ F (superop U.toContinuousLinearMap ρ) = TauCeti.traceCLM ℂ H ρ
  rw [superop_apply, TauCeti.traceCLM_apply, TauCeti.traceCLM_apply,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
    ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.comp_assoc,
    U.adjoint_comp_self, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

end TracePreserving

/-- A quantum channel from `H` to `F` (Definition 5 / `df:4`): a completely positive and
trace-preserving linear map `(H →L[ℂ] H) → (F →L[ℂ] F)`. -/
structure QuantumChannel (H F : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [FiniteDimensional ℂ F] where
  /-- Underlying completely positive map. -/
  toCP : (H →L[ℂ] H) →CP (F →L[ℂ] F)
  /-- Trace preservation property `Tr_F (toCP ρ) = Tr_H ρ`. -/
  trace_preserving' : IsTracePreserving toCP.toLinearMap

namespace QuantumChannel

/-- The identity quantum channel on `H`. -/
noncomputable def id (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] : QuantumChannel H H where
  toCP := CompletelyPositiveMap.id (H →L[ℂ] H)
  trace_preserving' := isTracePreserving_id

section API

variable {H F G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

instance : FunLike (QuantumChannel H F) (H →L[ℂ] H) (F →L[ℂ] F) where
  coe Φ := Φ.toCP
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; congr 1; exact DFunLike.coe_injective h

instance : LinearMapClass (QuantumChannel H F) ℂ (H →L[ℂ] H) (F →L[ℂ] F) where
  map_add Φ := map_add Φ.toCP
  map_smulₛₗ Φ := map_smulₛₗ Φ.toCP

@[ext] theorem ext {Φ Ψ : QuantumChannel H F} (h : ∀ ρ : H →L[ℂ] H, Φ ρ = Ψ ρ) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h
@[simp] theorem toCP_apply (Φ : QuantumChannel H F) (ρ : H →L[ℂ] H) : Φ.toCP ρ = Φ ρ := by rfl

/-- Underlying `ℂ`-linear map of a quantum channel. -/
noncomputable def toLinearMap (Φ : QuantumChannel H F) : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F) :=
  Φ.toCP.toLinearMap

theorem toLinearMap_def (Φ : QuantumChannel H F) : Φ.toLinearMap = Φ.toCP.toLinearMap := by rfl
@[simp] theorem toLinearMap_apply (Φ : QuantumChannel H F) (ρ : H →L[ℂ] H) :
    Φ.toLinearMap ρ = Φ ρ := by rfl

/-- Underlying continuous `ℂ`-linear map of a quantum channel. -/
noncomputable def toContinuousLinearMap (Φ : QuantumChannel H F) :
    (H →L[ℂ] H) →L[ℂ] (F →L[ℂ] F) := Φ.toCP.toContinuousLinearMap

theorem toContinuousLinearMap_def (Φ : QuantumChannel H F) :
    Φ.toContinuousLinearMap = Φ.toCP.toContinuousLinearMap := by rfl
@[simp] theorem toContinuousLinearMap_apply (Φ : QuantumChannel H F) (ρ : H →L[ℂ] H) :
    Φ.toContinuousLinearMap ρ = Φ ρ := by rfl
theorem isPositivePreserving (Φ : QuantumChannel H F) : IsPositivePreserving Φ.toLinearMap :=
  isPositivePreserving_of_cp Φ.toCP
theorem map_nonneg (Φ : QuantumChannel H F) {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) : 0 ≤ Φ ρ :=
  Φ.isPositivePreserving hρ
theorem isTracePreserving (Φ : QuantumChannel H F) : IsTracePreserving Φ.toLinearMap :=
  Φ.trace_preserving'
theorem trace_eq (Φ : QuantumChannel H F) (ρ : H →L[ℂ] H) :
    TauCeti.traceCLM ℂ F (Φ ρ) = TauCeti.traceCLM ℂ H ρ := Φ.trace_preserving' ρ
theorem id_toCP : (QuantumChannel.id H).toCP = CompletelyPositiveMap.id (H →L[ℂ] H) := by rfl
@[simp] theorem id_apply (ρ : H →L[ℂ] H) : QuantumChannel.id H ρ = ρ := by rfl

/-- Composition of quantum channels. -/
noncomputable def comp (Ψ : QuantumChannel F G) (Φ : QuantumChannel H F) :
    QuantumChannel H G where
  toCP := Ψ.toCP.comp Φ.toCP
  trace_preserving' := Ψ.isTracePreserving.comp Φ.isTracePreserving

theorem comp_toCP (Ψ : QuantumChannel F G) (Φ : QuantumChannel H F) :
    (Ψ.comp Φ).toCP = Ψ.toCP.comp Φ.toCP := by rfl
@[simp] theorem comp_apply (Ψ : QuantumChannel F G) (Φ : QuantumChannel H F) (ρ : H →L[ℂ] H) :
    Ψ.comp Φ ρ = Ψ (Φ ρ) := by rfl
theorem comp_assoc {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (Υ : QuantumChannel G K) (Ψ : QuantumChannel F G)
    (Φ : QuantumChannel H F) : (Υ.comp Ψ).comp Φ = Υ.comp (Ψ.comp Φ) := by ext ρ; rfl
@[simp] theorem id_comp (Φ : QuantumChannel H F) : (QuantumChannel.id F).comp Φ = Φ := by
  ext ρ; rfl
@[simp] theorem comp_id (Φ : QuantumChannel H F) : Φ.comp (QuantumChannel.id H) = Φ := by
  ext ρ; rfl

/-- Quantum channel `superop U` induced by a linear isometry `U : H →ₗᵢ[ℂ] F`. -/
noncomputable def ofLinearIsometry (U : H →ₗᵢ[ℂ] F) : QuantumChannel H F where
  toCP := superop U.toContinuousLinearMap
  trace_preserving' := superop_isTracePreserving_of_isometry U

theorem ofLinearIsometry_toCP (U : H →ₗᵢ[ℂ] F) :
    (ofLinearIsometry U).toCP = superop U.toContinuousLinearMap := by rfl
@[simp] theorem ofLinearIsometry_apply (U : H →ₗᵢ[ℂ] F) (ρ : H →L[ℂ] H) :
    ofLinearIsometry U ρ = U.toContinuousLinearMap ∘L ρ ∘L U.toContinuousLinearMap.adjoint :=
  superop_apply _ _

/-- Unitary quantum channel `superop U` induced by `U : H ≃ₗᵢ[ℂ] F`. -/
noncomputable def ofLinearIsometryEquiv (U : H ≃ₗᵢ[ℂ] F) : QuantumChannel H F :=
  ofLinearIsometry U.toLinearIsometry

theorem ofLinearIsometryEquiv_toCP (U : H ≃ₗᵢ[ℂ] F) :
    (ofLinearIsometryEquiv U).toCP = superop (U : H →L[ℂ] F) := by rfl
@[simp] theorem ofLinearIsometryEquiv_apply (U : H ≃ₗᵢ[ℂ] F) (ρ : H →L[ℂ] H) :
    ofLinearIsometryEquiv U ρ = (U : H →L[ℂ] F) ∘L ρ ∘L (U : H →L[ℂ] F).adjoint :=
  superop_apply _ _
@[simp] theorem ofLinearIsometryEquiv_refl :
    ofLinearIsometryEquiv (LinearIsometryEquiv.refl ℂ H) = QuantumChannel.id H := by
  ext ρ x; simp [← ContinuousLinearMap.one_def, ← ContinuousLinearMap.star_eq_adjoint]
theorem ofLinearIsometryEquiv_trans (U : H ≃ₗᵢ[ℂ] F) (V : F ≃ₗᵢ[ℂ] G) :
    ofLinearIsometryEquiv (U.trans V) =
      (ofLinearIsometryEquiv V).comp (ofLinearIsometryEquiv U) := by
  ext ρ
  have hcomp : (U.trans V : H →L[ℂ] G) = (V : F →L[ℂ] G) ∘L (U : H →L[ℂ] F) := by ext x; rfl
  rw [ofLinearIsometryEquiv_apply, hcomp, ← superop_apply, superop_comp, comp_apply]; rfl

end API

end QuantumChannel

section PhaseCovarianceNoGo

/-- Scaling a linear isometry equivalence by a unit-modulus complex scalar `ω`. -/
noncomputable def smulUnitEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] {ω : ℂ} (hω : ‖ω‖ = 1)
    (U : E₁ ≃ₗᵢ[ℂ] E₂) : E₁ ≃ₗᵢ[ℂ] E₂ where
  toFun x := ω • U x
  invFun y := star ω • U.symm y
  left_inv x := by
    have hmul : star ω * ω = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; norm_num
    simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]
    change (star ω * ω) • x = x; rw [hmul, one_smul]
  right_inv y := by
    have hmul : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; norm_num
    simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]
    change (ω * star ω) • y = y; rw [hmul, one_smul]
  map_add' x y := by simp [smul_add]
  map_smul' c x := by simp [smul_comm ω c]
  norm_map' x := by simp [norm_smul, hω]

@[simp] theorem smulUnitEquiv_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] {ω : ℂ}
    (hω : ‖ω‖ = 1) (U : E₁ ≃ₗᵢ[ℂ] E₂) (x : E₁) : smulUnitEquiv hω U x = ω • U x := by rfl
theorem coe_smulUnitEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] {ω : ℂ} (hω : ‖ω‖ = 1)
    (U : E₁ ≃ₗᵢ[ℂ] E₂) : (smulUnitEquiv hω U : E₁ →L[ℂ] E₂) = ω • (U : E₁ →L[ℂ] E₂) := by
  ext x; rfl

/-- Explicit phase-covariance counterexample on `EuclideanSpace ℂ (Fin 3)` showing that
`superop (unitaryReduction U ((-1 : ℂ) • Ω)) ≠ superop (unitaryReduction U Ω)` while
`superop ((-1 : ℂ) • Ω) = superop Ω` (refuting `(4.11)`, lines 2104-2106). -/
theorem phaseCovariance_counterexample :
    ∃ (H₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (U : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) (Ω Ω' : H₁ ≃ₗᵢ[ℂ] H₁),
      (Ω' : H₁ →L[ℂ] H₁) = (-1 : ℂ) • (Ω : H₁ →L[ℂ] H₁) ∧
      superop ((-1 : ℂ) • (Ω : H₁ →L[ℂ] H₁)) = superop (Ω : H₁ →L[ℂ] H₁) ∧
      superop (unitaryReduction U Ω' : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) ≠
        superop (unitaryReduction U Ω : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) := by
  let E := EuclideanSpace ℂ (Fin 3)
  let e0 : E := EuclideanSpace.single (0 : Fin 3) 1
  let e1 : E := EuclideanSpace.single (1 : Fin 3) 1
  let e2 : E := EuclideanSpace.single (2 : Fin 3) 1
  let H₁ : Submodule ℂ E := Submodule.span ℂ {e2}
  let U : E ≃ₗᵢ[ℂ] E := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (1 : Fin 3) 2)
  let Ω : H₁ ≃ₗᵢ[ℂ] H₁ := LinearIsometryEquiv.refl ℂ H₁
  let Ω' : H₁ ≃ₗᵢ[ℂ] H₁ := smulUnitEquiv (by simp : ‖(-1 : ℂ)‖ = 1) Ω
  have he2_mem : e2 ∈ H₁ := Submodule.subset_span (Set.mem_singleton e2)
  have horth : ∀ k ≠ (2 : Fin 3), EuclideanSpace.single k (1 : ℂ) ∈ H₁ᗮ := fun k hk => by
    rw [Submodule.mem_orthogonal]; rintro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp [hk.symm]
  let ψ0 : ↥H₁ᗮ := ⟨e0 + e1, H₁ᗮ.add_mem (horth 0 (by decide)) (horth 1 (by decide))⟩
  let φ_minus : ↥H₁ᗮ := ⟨e0 - e1, H₁ᗮ.sub_mem (horth 0 (by decide)) (horth 1 (by decide))⟩
  let φ1 : H₁ := ⟨e2, he2_mem⟩
  have hU0 : U e0 = e0 := EuclideanSpace.piLpCongrLeft_single (Equiv.swap (1 : Fin 3) 2) 0 1
  have hU1 : U e1 = e2 := EuclideanSpace.piLpCongrLeft_single (Equiv.swap (1 : Fin 3) 2) 1 1
  have hU2 : U e2 = e1 := EuclideanSpace.piLpCongrLeft_single (Equiv.swap (1 : Fin 3) 2) 2 1
  have hred_plus : unitaryReduction U Ω ψ0 = ψ0 := by
    symm; refine eq_unitaryReduction_of_reductionSystem (ψ₁ := φ1) (φ₁ := φ1) ?_
    rw [reductionSystem_def]; refine ⟨?_, rfl⟩
    change (e0 + e1) + e2 = U ((e0 + e1) + e2); rw [map_add, map_add, hU0, hU1, hU2]; abel
  have hred_minus : unitaryReduction U Ω' ψ0 = φ_minus := by
    symm; refine eq_unitaryReduction_of_reductionSystem
      (ψ₁ := ⟨-e2, H₁.neg_mem he2_mem⟩) (φ₁ := φ1) ?_
    rw [reductionSystem_def]; refine ⟨?_, ?_⟩
    · change (e0 - e1) + e2 = U ((e0 + e1) + (-e2))
      rw [map_add, map_add, map_neg, hU0, hU1, hU2]; abel
    · change -e2 = ((-1 : ℂ) • e2); simp
  have hin : ∀ i j : Fin 3, ⟪EuclideanSpace.single i (1 : ℂ),
      EuclideanSpace.single j (1 : ℂ)⟫_ℂ = if i = j then 1 else 0 := fun i j => by
    rw [EuclideanSpace.inner_single_left]; simp
  have hne : superop (unitaryReduction U Ω' : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) ≠
      superop (unitaryReduction U Ω : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) := by
    intro heq
    have happly := DFunLike.congr_fun
      (DFunLike.congr_fun heq (InnerProductSpace.rankOne ℂ ψ0 ψ0)) ψ0
    simp only [superop_rankOne, InnerProductSpace.rankOne_apply] at happly
    have hL : (unitaryReduction U Ω' : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) ψ0 = φ_minus := hred_minus
    have hR : (unitaryReduction U Ω : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) ψ0 = ψ0 := hred_plus
    rw [hL, hR] at happly
    have hin_minus : ⟪φ_minus, ψ0⟫_ℂ = 0 := by
      change ⟪e0 - e1, e0 + e1⟫_ℂ = 0
      rw [inner_sub_left, inner_add_right, inner_add_right, hin 0 0, hin 0 1, hin 1 0, hin 1 1]
      simp
    have hin_plus : ⟪ψ0, ψ0⟫_ℂ = 2 := by
      change ⟪e0 + e1, e0 + e1⟫_ℂ = 2
      rw [inner_add_left, inner_add_right, inner_add_right, hin 0 0, hin 0 1, hin 1 0, hin 1 1]
      simp; norm_num
    rw [hin_minus, zero_smul, hin_plus] at happly
    have hcoord := congrArg (fun v : ↥H₁ᗮ => (v : E) 0) happly.symm
    have h0coord : (e0 + e1 : E) 0 = 1 := by rw [PiLp.add_apply]; simp [e0, e1]
    change (2 : ℂ) * (e0 + e1 : E) 0 = 0 at hcoord; rw [h0coord, mul_one] at hcoord
    norm_num at hcoord
  exact ⟨H₁, U, Ω, Ω', coe_smulUnitEquiv _ Ω,
    superop_smul_circle (by simp : ‖(-1 : ℂ)‖ = 1) _, hne⟩

/-- No channel-reduction rule taking `(T, R)` to a channel `H₁ᗮ → F₁ᗮ` can send
`(superop U, superop Ω)` to `superop (unitaryReduction U Ω)` for all unitary `(U, Ω)` on
`EuclideanSpace ℂ (Fin 3)`. -/
theorem not_exists_channelReduction_respecting_unitary :
    ∃ (H₁ F₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3))),
      ¬ ∃ (red : QuantumChannel (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3)) →
          QuantumChannel F₁ H₁ → QuantumChannel ↥H₁ᗮ ↥F₁ᗮ),
        ∀ (U : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) (Ω : F₁ ≃ₗᵢ[ℂ] H₁),
          (red (QuantumChannel.ofLinearIsometryEquiv U)
            (QuantumChannel.ofLinearIsometryEquiv Ω)).toCP =
            superop (unitaryReduction U Ω : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ) := by
  rcases phaseCovariance_counterexample with ⟨H₁, U, Ω, Ω', hΩ'_clm, hsup_eq, hne⟩
  refine ⟨H₁, H₁, ?_⟩; rintro ⟨red, hred⟩
  have hchan :
      QuantumChannel.ofLinearIsometryEquiv Ω' = QuantumChannel.ofLinearIsometryEquiv Ω := by
    ext ρ
    rw [QuantumChannel.ofLinearIsometryEquiv_apply, QuantumChannel.ofLinearIsometryEquiv_apply,
      ← superop_apply, ← superop_apply, hΩ'_clm, hsup_eq]
  have h1 := hred U Ω'; rw [hchan] at h1; exact hne (h1.symm.trans (hred U Ω))

end PhaseCovarianceNoGo

section PositiveTraceNorm

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private lemma nonneg_eq_sum_rankOne {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) :
    ∃ (m : ℕ) (u : Fin m → H), ρ = ∑ i : Fin m, InnerProductSpace.rankOne ℂ (u i) (u i) :=
  ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ)

theorem traceCLM_rankOne (x y : H) :
    TauCeti.traceCLM ℂ H (InnerProductSpace.rankOne ℂ x y) = ⟪y, x⟫_ℂ :=
  (TauCeti.traceCLM_apply _).trans (InnerProductSpace.trace_rankOne x y)

/-- Positive trace norm `‖ρ‖_t := Re (Tr ρ)` (Definition 6 / `df:6`), coinciding with `Tr ρ` on
positive operators `0 ≤ ρ`. -/
noncomputable def posTraceNorm (ρ : H →L[ℂ] H) : ℝ := (TauCeti.traceCLM ℂ H ρ).re

theorem posTraceNorm_def (ρ : H →L[ℂ] H) : posTraceNorm ρ = (TauCeti.traceCLM ℂ H ρ).re := by rfl
@[simp] theorem posTraceNorm_zero : posTraceNorm (0 : H →L[ℂ] H) = 0 := by simp [posTraceNorm_def]
theorem posTraceNorm_add (ρ σ : H →L[ℂ] H) :
    posTraceNorm (ρ + σ) = posTraceNorm ρ + posTraceNorm σ := by simp [posTraceNorm_def]
theorem posTraceNorm_sub (ρ σ : H →L[ℂ] H) :
    posTraceNorm (ρ - σ) = posTraceNorm ρ - posTraceNorm σ := by simp [posTraceNorm_def]
theorem posTraceNorm_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) :
    posTraceNorm (∑ i ∈ s, f i) = ∑ i ∈ s, posTraceNorm (f i) := by simp [posTraceNorm_def]
theorem posTraceNorm_smul_real (c : ℝ) (ρ : H →L[ℂ] H) :
    posTraceNorm ((c : ℂ) • ρ) = c * posTraceNorm ρ := by simp [posTraceNorm_def]
theorem posTraceNorm_smul_nonneg {c : ℝ} (_ : 0 ≤ c) {ρ : H →L[ℂ] H} (_ : 0 ≤ ρ) :
    posTraceNorm ((c : ℂ) • ρ) = c * posTraceNorm ρ := posTraceNorm_smul_real c ρ
@[simp] theorem posTraceNorm_rankOne_self (x : H) :
    posTraceNorm (InnerProductSpace.rankOne ℂ x x) = ‖x‖ ^ 2 := by
  rw [posTraceNorm_def, traceCLM_rankOne, inner_self_eq_norm_sq_to_K]; norm_cast

theorem traceCLM_re_of_nonneg {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) :
    (TauCeti.traceCLM ℂ H ρ : ℂ) = ((TauCeti.traceCLM ℂ H ρ).re : ℂ) := by
  rcases nonneg_eq_sum_rankOne hρ with ⟨m, u, rfl⟩
  simp only [map_sum, traceCLM_rankOne, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
    Complex.re_sum]
  norm_cast

theorem posTraceNorm_nonneg {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) : 0 ≤ posTraceNorm ρ := by
  rcases nonneg_eq_sum_rankOne hρ with ⟨m, u, rfl⟩; rw [posTraceNorm_sum]
  exact Finset.sum_nonneg fun i _ => by rw [posTraceNorm_rankOne_self]; positivity

theorem posTraceNorm_eq_zero_iff {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) : posTraceNorm ρ = 0 ↔ ρ = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, posTraceNorm_zero]⟩
  rcases nonneg_eq_sum_rankOne hρ with ⟨m, u, rfl⟩; rw [posTraceNorm_sum] at h
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      posTraceNorm (InnerProductSpace.rankOne ℂ (u i) (u i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
      rw [posTraceNorm_rankOne_self]; positivity).mp h
  refine Finset.sum_eq_zero fun i hi => ?_
  have hu : ‖u i‖ ^ 2 = 0 := by simpa [posTraceNorm_rankOne_self] using hterm i hi
  have hui : u i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu); simp [hui]

theorem posTraceNorm_pos_of_ne_zero {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) (hne : ρ ≠ 0) :
    0 < posTraceNorm ρ :=
  lt_of_le_of_ne (posTraceNorm_nonneg hρ) (fun h => hne ((posTraceNorm_eq_zero_iff hρ).mp h.symm))

theorem posTraceNorm_map_of_isTracePreserving {Φ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)}
    (hΦ : IsTracePreserving Φ) (ρ : H →L[ℂ] H) : posTraceNorm (Φ ρ) = posTraceNorm ρ := by
  simp [posTraceNorm_def, hΦ ρ]

@[simp] theorem posTraceNorm_quantumChannel [CompleteSpace H] [CompleteSpace F]
    (Φ : QuantumChannel H F) (ρ : H →L[ℂ] H) : posTraceNorm (Φ ρ) = posTraceNorm ρ :=
  posTraceNorm_map_of_isTracePreserving Φ.isTracePreserving ρ

/-- Operator norm is bounded above by the positive trace norm on `0 ≤ ρ`. -/
theorem norm_le_posTraceNorm {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) : ‖ρ‖ ≤ posTraceNorm ρ := by
  rcases nonneg_eq_sum_rankOne hρ with ⟨m, u, rfl⟩
  calc ‖∑ i : Fin m, InnerProductSpace.rankOne ℂ (u i) (u i)‖
      ≤ ∑ i : Fin m, ‖InnerProductSpace.rankOne ℂ (u i) (u i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, ‖u i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [InnerProductSpace.norm_rankOne, sq]
    _ = posTraceNorm (∑ i : Fin m, InnerProductSpace.rankOne ℂ (u i) (u i)) := by
        rw [posTraceNorm_sum]
        exact Finset.sum_congr rfl fun i _ => (posTraceNorm_rankOne_self (u i)).symm

/-- Absolute value of `posTraceNorm` is bounded by `dim(H) * ‖ρ‖` for any `ρ`. -/
theorem abs_posTraceNorm_le_finrank_mul_norm (ρ : H →L[ℂ] H) :
    |posTraceNorm ρ| ≤ (Module.finrank ℂ H : ℝ) * ‖ρ‖ := by
  let b := stdOrthonormalBasis ℂ H
  have htr : TauCeti.traceCLM ℂ H ρ = ∑ i, ⟪b i, ρ (b i)⟫_ℂ := by
    rw [TauCeti.traceCLM_apply]; exact LinearMap.trace_eq_sum_inner (ρ : H →ₗ[ℂ] H) b
  rw [posTraceNorm_def, htr, Complex.re_sum]
  calc |∑ i : Fin (Module.finrank ℂ H), (⟪b i, ρ (b i)⟫_ℂ).re|
      ≤ ∑ i : Fin (Module.finrank ℂ H), |(⟪b i, ρ (b i)⟫_ℂ).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (Module.finrank ℂ H), ‖ρ‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |(⟪b i, ρ (b i)⟫_ℂ).re| ≤ ‖⟪b i, ρ (b i)⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖b i‖ * ‖ρ (b i)‖ := norm_inner_le_norm _ _
          _ ≤ ‖b i‖ * (‖ρ‖ * ‖b i‖) := mul_le_mul_of_nonneg_left (ρ.le_opNorm _) (norm_nonneg _)
          _ = ‖ρ‖ := by simp [b.orthonormal.1 i]
    _ = (Module.finrank ℂ H : ℝ) * ‖ρ‖ := by simp

theorem posTraceNorm_le_finrank_mul_norm (ρ : H →L[ℂ] H) :
    posTraceNorm ρ ≤ (Module.finrank ℂ H : ℝ) * ‖ρ‖ :=
  (le_abs_self _).trans (abs_posTraceNorm_le_finrank_mul_norm ρ)

omit [FiniteDimensional ℂ H] in
/-- Complex polarization identity expressing `4 • rankOne ℂ x y` as a linear combination of
rank-one positive operators. -/
theorem rankOne_polarization (x y : H) :
    (4 : ℂ) • InnerProductSpace.rankOne ℂ x y =
      InnerProductSpace.rankOne ℂ (x + y) (x + y) -
        InnerProductSpace.rankOne ℂ (x - y) (x - y) +
        Complex.I • InnerProductSpace.rankOne ℂ (x + Complex.I • y) (x + Complex.I • y) -
        Complex.I • InnerProductSpace.rankOne ℂ (x - Complex.I • y) (x - Complex.I • y) := by
  ext z
  simp only [smul_apply, add_apply, sub_apply, InnerProductSpace.rankOne_apply, inner_add_left,
    inner_sub_left, inner_smul_left, Complex.conj_I, smul_add, smul_sub, smul_smul]
  match_scalars
  · ring_nf; simp [Complex.I_sq]; ring
  · ring_nf; simp [Complex.I_sq]

/-- Every operator `ρ : H →L[ℂ] H` on a finite-dimensional complex Hilbert space is a finite
`ℂ`-linear combination of positive rank-one operators `rankOne ℂ u u`. -/
theorem exists_sum_smul_rankOne (ρ : H →L[ℂ] H) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (u : Fin m → H),
      ρ = ∑ k : Fin m, c k • InnerProductSpace.rankOne ℂ (u k) (u k) := by
  let b := stdOrthonormalBasis ℂ H; let n := Module.finrank ℂ H
  have hdecomp : ρ = ∑ i : Fin n, ∑ j : Fin n,
      ⟪b i, ρ (b j)⟫_ℂ • InnerProductSpace.rankOne ℂ (b i) (b j) := by
    ext z; simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    have hz : z = ∑ j : Fin n, ⟪b j, z⟫_ℂ • b j := (b.sum_repr' z).symm
    conv_lhs => rw [hz, map_sum]
    simp_rw [map_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpb : ρ (b j) = ∑ i : Fin n, ⟪b i, ρ (b j)⟫_ℂ • b i := (b.sum_repr' (ρ (b j))).symm
    conv_lhs => rw [hpb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_smul, smul_smul, mul_comm]
  let e : (Fin n × Fin n) × Fin 4 ≃ Fin (n * n * 4) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
  let c0 : (Fin n × Fin n) × Fin 4 → ℂ := fun p => match p.2 with
    | 0 => ⟪b p.1.1, ρ (b p.1.2)⟫_ℂ / 4 | 1 => -(⟪b p.1.1, ρ (b p.1.2)⟫_ℂ / 4)
    | 2 => (⟪b p.1.1, ρ (b p.1.2)⟫_ℂ / 4) * Complex.I
    | 3 => -((⟪b p.1.1, ρ (b p.1.2)⟫_ℂ / 4) * Complex.I)
  let u0 : (Fin n × Fin n) × Fin 4 → H := fun p => match p.2 with
    | 0 => b p.1.1 + b p.1.2 | 1 => b p.1.1 - b p.1.2
    | 2 => b p.1.1 + Complex.I • b p.1.2 | 3 => b p.1.1 - Complex.I • b p.1.2
  refine ⟨n * n * 4, fun k => c0 (e.symm k), fun k => u0 (e.symm k), ?_⟩
  have hsum := e.symm.sum_comp (fun p => c0 p • InnerProductSpace.rankOne ℂ (u0 p) (u0 p))
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_prod_type]; conv_lhs => rw [hdecomp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp := congrArg (fun T : H →L[ℂ] H => (⟪b i, ρ (b j)⟫_ℂ / 4) • T)
    (rankOne_polarization (b i) (b j))
  rw [smul_smul, div_mul_cancel₀ _ (by norm_num)] at hp
  rw [hp, Fin.sum_univ_four]
  simp only [c0, u0, smul_add, smul_sub, smul_smul, neg_smul]; abel

end PositiveTraceNorm

section OperatorTraceNorm

variable {H F G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- The superoperator trace norm `‖T‖_t` of a positive-preserving linear map `T`
(Definition 6 / `df:6`). Returns `0` when `H` is a subsingleton. -/
noncomputable def opTraceNorm (T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)) : ℝ :=
  sSup { x : ℝ | ∃ ρ : H →L[ℂ] H, 0 ≤ ρ ∧ posTraceNorm ρ = 1 ∧ posTraceNorm (T ρ) = x }

theorem opTraceNorm_def (T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)) : opTraceNorm T =
    sSup { x : ℝ | ∃ ρ : H →L[ℂ] H, 0 ≤ ρ ∧ posTraceNorm ρ = 1 ∧ posTraceNorm (T ρ) = x } := by
  rfl
theorem opTraceNorm_of_subsingleton [Subsingleton H]
    (T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)) : opTraceNorm T = 0 := by
  have hempty : { x : ℝ | ∃ ρ : H →L[ℂ] H,
      0 ≤ ρ ∧ posTraceNorm ρ = 1 ∧ posTraceNorm (T ρ) = x } = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro ρ _ htr _; rw [Subsingleton.elim ρ 0, posTraceNorm_zero] at htr; norm_num at htr
  rw [opTraceNorm_def, hempty, Real.sSup_empty]
theorem bddAbove_opTraceNorm {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (_ : IsPositivePreserving T) :
    BddAbove
      { x : ℝ | ∃ ρ : H →L[ℂ] H, 0 ≤ ρ ∧ posTraceNorm ρ = 1 ∧ posTraceNorm (T ρ) = x } := by
  let Tc : (H →L[ℂ] H) →L[ℂ] (F →L[ℂ] F) := T.toContinuousLinearMap
  refine ⟨(Module.finrank ℂ F : ℝ) * ‖Tc‖, ?_⟩; rintro x ⟨ρ, hρ, htr, rfl⟩
  calc posTraceNorm (T ρ)
      ≤ (Module.finrank ℂ F : ℝ) * ‖Tc ρ‖ := posTraceNorm_le_finrank_mul_norm _
    _ ≤ (Module.finrank ℂ F : ℝ) * (‖Tc‖ * ‖ρ‖) := by gcongr; exact Tc.le_opNorm ρ
    _ ≤ (Module.finrank ℂ F : ℝ) * (‖Tc‖ * posTraceNorm ρ) := by
        gcongr; exact norm_le_posTraceNorm hρ
    _ = (Module.finrank ℂ F : ℝ) * ‖Tc‖ := by rw [htr, mul_one]
theorem opTraceNorm_nonneg {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (hT : IsPositivePreserving T) :
    0 ≤ opTraceNorm T := by
  rw [opTraceNorm_def]; refine Real.sSup_nonneg ?_; rintro x ⟨ρ, hρ, _, rfl⟩
  exact posTraceNorm_nonneg (hT hρ)
theorem opTraceNorm_le_of_forall {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ρ : H →L[ℂ] H, 0 ≤ ρ → posTraceNorm ρ = 1 → posTraceNorm (T ρ) ≤ M) :
    opTraceNorm T ≤ M := by
  rw [opTraceNorm_def]; refine Real.sSup_le ?_ hM; rintro x ⟨ρ, hρ, htr, rfl⟩; exact h ρ hρ htr
theorem opTraceNorm_apply_le {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (hT : IsPositivePreserving T)
    {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) : posTraceNorm (T ρ) ≤ opTraceNorm T * posTraceNorm ρ := by
  by_cases h0 : ρ = 0
  · simp [h0]
  · have hpos : 0 < posTraceNorm ρ := posTraceNorm_pos_of_ne_zero hρ h0
    set c : ℝ := posTraceNorm ρ; let ρ' : H →L[ℂ] H := ((c⁻¹ : ℝ) : ℂ) • ρ
    have hρ' : 0 ≤ ρ' := nonneg_smul_real (inv_nonneg.mpr hpos.le) hρ
    have htr' : posTraceNorm ρ' = 1 := by rw [posTraceNorm_smul_real, inv_mul_cancel₀ hpos.ne']
    have hsup : posTraceNorm (T ρ') ≤ opTraceNorm T :=
      le_csSup (bddAbove_opTraceNorm hT) ⟨ρ', hρ', htr', rfl⟩
    rw [map_smul, posTraceNorm_smul_real, inv_mul_le_iff₀ hpos, mul_comm] at hsup; exact hsup
theorem opTraceNorm_le_of_forall_nonneg {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ρ : H →L[ℂ] H, 0 ≤ ρ → posTraceNorm (T ρ) ≤ M * posTraceNorm ρ) :
    opTraceNorm T ≤ M := opTraceNorm_le_of_forall hM fun ρ hρ htr => by simpa [htr] using h ρ hρ
theorem opTraceNorm_comp_le {S : (F →L[ℂ] F) →ₗ[ℂ] (G →L[ℂ] G)}
    {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (hS : IsPositivePreserving S)
    (hT : IsPositivePreserving T) : opTraceNorm (S.comp T) ≤ opTraceNorm S * opTraceNorm T := by
  refine opTraceNorm_le_of_forall (mul_nonneg (opTraceNorm_nonneg hS) (opTraceNorm_nonneg hT))
    fun ρ hρ htr => ?_
  rw [LinearMap.comp_apply]
  calc posTraceNorm (S (T ρ)) ≤ opTraceNorm S * posTraceNorm (T ρ) :=
        opTraceNorm_apply_le hS (hT hρ)
    _ ≤ opTraceNorm S * (opTraceNorm T * posTraceNorm ρ) :=
        mul_le_mul_of_nonneg_left (opTraceNorm_apply_le hT hρ) (opTraceNorm_nonneg hS)
    _ = opTraceNorm S * opTraceNorm T := by rw [htr, mul_one]
theorem opTraceNorm_pow_le {T : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)} (hT : IsPositivePreserving T)
    (n : ℕ) : opTraceNorm (T ^ n) ≤ (opTraceNorm T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact opTraceNorm_le_of_forall zero_le_one fun _ _ htr => by simp [htr]
  | succ _ ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp]
    exact (opTraceNorm_comp_le hT (hT.pow _)).trans
      (mul_le_mul_of_nonneg_left ih (opTraceNorm_nonneg hT))
theorem opTraceNorm_add_le {T₁ T₂ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)}
    (h₁ : IsPositivePreserving T₁) (h₂ : IsPositivePreserving T₂) :
    opTraceNorm (T₁ + T₂) ≤ opTraceNorm T₁ + opTraceNorm T₂ := by
  refine opTraceNorm_le_of_forall (add_nonneg (opTraceNorm_nonneg h₁) (opTraceNorm_nonneg h₂))
    fun ρ hρ htr => ?_
  rw [LinearMap.add_apply, posTraceNorm_add]
  have h1 := opTraceNorm_apply_le h₁ hρ; have h2 := opTraceNorm_apply_le h₂ hρ
  rw [htr, mul_one] at h1 h2; exact add_le_add h1 h2
theorem opTraceNorm_sum_le {ι : Type*} (s : Finset ι) {T : ι → (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)}
    (hT : ∀ i ∈ s, IsPositivePreserving (T i)) :
    opTraceNorm (∑ i ∈ s, T i) ≤ ∑ i ∈ s, opTraceNorm (T i) := by
  refine opTraceNorm_le_of_forall
    (Finset.sum_nonneg fun i hi => opTraceNorm_nonneg (hT i hi)) fun ρ hρ htr => ?_
  rw [LinearMap.sum_apply, posTraceNorm_sum]; refine Finset.sum_le_sum fun i hi => ?_
  have hi_le := opTraceNorm_apply_le (hT i hi) hρ; rwa [htr, mul_one] at hi_le
theorem opTraceNorm_smul_nonneg {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)}
    (hT : IsPositivePreserving T) {c : ℝ} (hc : 0 ≤ c) :
    opTraceNorm ((c : ℂ) • T) = c * opTraceNorm T := by
  apply le_antisymm
  · refine opTraceNorm_le_of_forall (mul_nonneg hc (opTraceNorm_nonneg hT)) fun ρ hρ htr => ?_
    rw [LinearMap.smul_apply, posTraceNorm_smul_real]
    have h1 := opTraceNorm_apply_le hT hρ; rw [htr, mul_one] at h1
    exact mul_le_mul_of_nonneg_left h1 hc
  · by_cases hc0 : c = 0
    · subst hc0; simpa using opTraceNorm_nonneg (hT.smul_nonneg hc)
    · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hpos), inv_mul_cancel_left₀ hc0]
      refine opTraceNorm_le_of_forall
        (mul_nonneg (inv_nonneg.mpr hc) (opTraceNorm_nonneg (hT.smul_nonneg hc)))
        fun ρ hρ htr => ?_
      have h1 := opTraceNorm_apply_le (hT.smul_nonneg hc) hρ
      rw [htr, mul_one, LinearMap.smul_apply, posTraceNorm_smul_real] at h1
      rwa [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
theorem opTraceNorm_le_of_le {T₁ T₂ : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)}
    (h₂ : IsPositivePreserving T₂) (hle : ∀ ρ : H →L[ℂ] H, 0 ≤ ρ → T₁ ρ ≤ T₂ ρ) :
    opTraceNorm T₁ ≤ opTraceNorm T₂ := by
  refine opTraceNorm_le_of_forall (opTraceNorm_nonneg h₂) fun ρ hρ htr => ?_
  have hpos_diff : 0 ≤ posTraceNorm (T₂ ρ) - posTraceNorm (T₁ ρ) := by
    rw [← posTraceNorm_sub]; exact posTraceNorm_nonneg (sub_nonneg.mpr (hle ρ hρ))
  calc posTraceNorm (T₁ ρ) ≤ posTraceNorm (T₂ ρ) := sub_nonneg.mp hpos_diff
    _ ≤ opTraceNorm T₂ := by simpa [htr] using opTraceNorm_apply_le h₂ hρ

private theorem exists_rankOne_posTraceNorm_eq_one [Nontrivial H] :
    ∃ ρ : H →L[ℂ] H, 0 ≤ ρ ∧ posTraceNorm ρ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H); let x : H := (‖v‖⁻¹ : ℂ) • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact ⟨InnerProductSpace.rankOne ℂ x x,
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self x),
    by simp [posTraceNorm_rankOne_self, hx]⟩

theorem opTraceNorm_id_le : opTraceNorm (LinearMap.id : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) ≤ 1 :=
  opTraceNorm_le_of_forall zero_le_one fun _ _ htr => by simp [htr]
theorem opTraceNorm_id [Nontrivial H] :
    opTraceNorm (LinearMap.id : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) = 1 := by
  apply le_antisymm opTraceNorm_id_le
  rcases exists_rankOne_posTraceNorm_eq_one (H := H) with ⟨ρ, hρ, htr⟩
  calc (1 : ℝ) = posTraceNorm (LinearMap.id ρ) := by simp [htr]
    _ ≤ opTraceNorm (LinearMap.id : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :=
      le_csSup (bddAbove_opTraceNorm isPositivePreserving_id) ⟨ρ, hρ, htr, rfl⟩
theorem opTraceNorm_quantumChannel_le [CompleteSpace H] [CompleteSpace F]
    (Φ : QuantumChannel H F) : opTraceNorm Φ.toLinearMap ≤ 1 :=
  opTraceNorm_le_of_forall zero_le_one fun ρ _ htr => by
    rw [QuantumChannel.toLinearMap_apply, posTraceNorm_quantumChannel, htr]
@[simp] theorem opTraceNorm_quantumChannel [CompleteSpace H] [CompleteSpace F] [Nontrivial H]
    (Φ : QuantumChannel H F) : opTraceNorm Φ.toLinearMap = 1 := by
  apply le_antisymm (opTraceNorm_quantumChannel_le Φ)
  rcases exists_rankOne_posTraceNorm_eq_one (H := H) with ⟨ρ, hρ, htr⟩
  calc (1 : ℝ) = posTraceNorm (Φ.toLinearMap ρ) := by simp [htr]
    _ ≤ opTraceNorm Φ.toLinearMap :=
      le_csSup (bddAbove_opTraceNorm Φ.isPositivePreserving) ⟨ρ, hρ, htr, rfl⟩

end OperatorTraceNorm

section SeriesControl

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Absolute convergence of a sequence of positive operators in `posTraceNorm` implies
norm-summability (and hence summability in the Banach space `H →L[ℂ] H`). -/
theorem summable_norm_of_summable_posTraceNorm {ι : Type*} {f : ι → H →L[ℂ] H}
    (hf : ∀ n, 0 ≤ f n) (hsum : Summable (fun n => posTraceNorm (f n))) :
    Summable (fun n => ‖f n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_le_posTraceNorm (hf n)) hsum
theorem summable_of_summable_posTraceNorm [CompleteSpace H] {ι : Type*} {f : ι → H →L[ℂ] H}
    (hf : ∀ n, 0 ≤ f n) (hsum : Summable (fun n => posTraceNorm (f n))) : Summable f :=
  (summable_norm_of_summable_posTraceNorm hf hsum).of_norm
theorem summable_posTraceNorm_map {ι : Type*} {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)}
    (hT : IsPositivePreserving T) {f : ι → H →L[ℂ] H} (hf : ∀ n, 0 ≤ f n)
    (hsum : Summable (fun n => posTraceNorm (f n))) :
    Summable (fun n => posTraceNorm (T (f n))) :=
  Summable.of_nonneg_of_le (fun n => posTraceNorm_nonneg (hT (hf n)))
    (fun n => opTraceNorm_apply_le hT (hf n)) (hsum.mul_left (opTraceNorm T))
theorem summable_norm_map_of_summable_posTraceNorm {ι : Type*}
    {T : (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (hT : IsPositivePreserving T) {f : ι → H →L[ℂ] H}
    (hf : ∀ n, 0 ≤ f n) (hsum : Summable (fun n => posTraceNorm (f n))) :
    Summable (fun n => ‖T (f n)‖) :=
  summable_norm_of_summable_posTraceNorm (fun n => hT (hf n))
    (summable_posTraceNorm_map hT hf hsum)

/-- If a family of positive-preserving maps `S n` has summable `opTraceNorm`, then `S n ρ` is
norm-summable for every operator `ρ` (not necessarily positive). -/
theorem summable_apply_of_summable_opTraceNorm {ι : Type*}
    {S : ι → (H →L[ℂ] H) →ₗ[ℂ] (F →L[ℂ] F)} (hS : ∀ n, IsPositivePreserving (S n))
    (hsum : Summable (fun n => opTraceNorm (S n))) (ρ : H →L[ℂ] H) :
    Summable (fun n => ‖S n ρ‖) := by
  have hpos : ∀ {σ : H →L[ℂ] H}, 0 ≤ σ → Summable (fun n => ‖S n σ‖) := fun {σ} hσ =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (norm_le_posTraceNorm (hS n hσ)).trans (opTraceNorm_apply_le (hS n) hσ))
      (hsum.mul_right (posTraceNorm σ))
  rcases exists_sum_smul_rankOne ρ with ⟨m, c, u, rfl⟩
  have hterm : ∀ k : Fin m,
      Summable (fun n => ‖c k‖ * ‖S n (InnerProductSpace.rankOne ℂ (u k) (u k))‖) :=
    fun k => (hpos (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self (u k)))).mul_left ‖c k‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_sum (s := Finset.univ) fun k _ => hterm k)
  rw [map_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_smul, norm_smul]

/-- If `T` is positive-preserving and `∑ ‖T ^ n‖_t` converges, then `‖(T ^ n) ρ‖` is summable for
every operator `ρ` (not necessarily positive). -/
theorem summable_apply_of_summable_opTraceNorm_pow {T : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)}
    (hT : IsPositivePreserving T) (hsum : Summable (fun n : ℕ => opTraceNorm (T ^ n)))
    (ρ : H →L[ℂ] H) : Summable (fun n : ℕ => ‖(T ^ n) ρ‖) :=
  summable_apply_of_summable_opTraceNorm (S := fun n : ℕ => T ^ n) (fun n => hT.pow n) hsum ρ

end SeriesControl

section Lemma4

variable {H F G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

/-- Lemma 4 (`lm:4`): if `E : ι → (H →L[ℂ] H) →CP (F →L[ℂ] F)` sums to a trace-preserving map
and each `S i : QuantumChannel F G` is a quantum channel, then `∑ i, S i ∘ E i` is a quantum
channel. -/
noncomputable def quantumChannel_sum_comp {ι : Type*} [Fintype ι]
    (E : ι → (H →L[ℂ] H) →CP (F →L[ℂ] F))
    (hE : IsTracePreserving (∑ i : ι, (E i).toLinearMap))
    (S : ι → QuantumChannel F G) : QuantumChannel H G where
  toCP := sumCP Finset.univ (fun i => (S i).toCP.comp (E i))
  trace_preserving' ρ := by
    rw [sumCP_toLinearMap, LinearMap.sum_apply, map_sum]
    calc ∑ i : ι, TauCeti.traceCLM ℂ G (((S i).toCP.comp (E i)).toLinearMap ρ)
        = ∑ i : ι, TauCeti.traceCLM ℂ F (E i ρ) :=
          Finset.sum_congr rfl fun i _ => (S i).trace_eq (E i ρ)
      _ = TauCeti.traceCLM ℂ F ((∑ i : ι, (E i).toLinearMap) ρ) := by
          simp only [map_sum, LinearMap.sum_apply]; rfl
      _ = TauCeti.traceCLM ℂ H ρ := hE ρ

theorem quantumChannel_sum_comp_toCP {ι : Type*} [Fintype ι]
    (E : ι → (H →L[ℂ] H) →CP (F →L[ℂ] F))
    (hE : IsTracePreserving (∑ i : ι, (E i).toLinearMap))
    (S : ι → QuantumChannel F G) :
    (quantumChannel_sum_comp E hE S).toCP =
      sumCP Finset.univ (fun i => (S i).toCP.comp (E i)) := by rfl
@[simp] theorem quantumChannel_sum_comp_apply {ι : Type*} [Fintype ι]
    (E : ι → (H →L[ℂ] H) →CP (F →L[ℂ] F))
    (hE : IsTracePreserving (∑ i : ι, (E i).toLinearMap))
    (S : ι → QuantumChannel F G) (ρ : H →L[ℂ] H) :
    quantumChannel_sum_comp E hE S ρ = ∑ i : ι, S i (E i ρ) := by
  rw [← QuantumChannel.toCP_apply, quantumChannel_sum_comp_toCP, sumCP_apply]; rfl

end Lemma4

end Papers.arxiv_2407_19536
