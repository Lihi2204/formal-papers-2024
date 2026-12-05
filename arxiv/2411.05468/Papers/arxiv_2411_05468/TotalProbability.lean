module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Hofer-Szabó, Szilárd Szalay,
   "Noncommuting common causes revisited", arXiv:2411.05468 (v1),
   https://arxiv.org/abs/2411.05468v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05468.TwoQubitFamilies

/-!
# Common Cause Systems and the Law of Total Probability: Theory and Example 1

Formalizes Section 4.1 (`\label{sec:CCSLTP.theory}`: Proposition 11 `\label{prop:CommLTP}`, trace
LTP `\label{eq:LTPrho}`, Lemma 12 `\label{lem:dxdLTPatomicgen}`, Lemma 13
`\label{lem:2x2LTPSpec}`, and diagonal-unitary invariance) together with Section 4.2 Example 1 and
product-family LTP results (`cltpVec`, `cltpStateVec`, Table 1 row 1 indeterminism refutation,
`ccsClassVec`, and Table 1 row 3 `ccsGaborVec` errata) of Hofer-Szabó and Szalay,
*Noncommuting common causes revisited* (`arXiv:2411.05468v1`).

## Source correspondence
* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{prop:CommLTP}`, `\label{eq:CCSGabor}`.

## Formalization Notes
* Table 1 row 1 (`L2100`): `binaryEventPartition stdEventA` is
  indeterministic in `pureState cltpStateVec` (`not_isDeterministicCCS_binary_cltpStateVec`).
* Table 1 row 3 (`ccsGaborVec`): `ObeysLTP` holds in state `φ` iff all four
  joint atoms have probability `1/4` (`obeysLTP_ccsGaborVec_iff_uniform`), forcing `corrDelta = 0`
  (`not_isCorrelated_of_obeysLTP_ccsGaborVec`).
-/

public section
open scoped ComplexOrder InnerProductSpace TensorProduct
namespace Papers.arxiv_2411_05468

section GeneralAlgebraLTP
variable {N : Type*} [CStarAlgebra N] {K : Type*} [Fintype K]
/-- Classical Lüders identity (`L1211`): if every `C k` commutes with `X`, `condExpect C X = X`. -/
theorem condExpect_eq_self_of_commute {C : K → N} (hC : IsPartition C) {X : N}
    (hcomm : ∀ k, Commute (C k) X) : condExpect C X = X := by
  rcases isPartition_iff.mp hC with ⟨hproj, -, hsum⟩
  have hterm (k : K) : C k * X * C k = C k * X := by
    rw [mul_assoc, (hcomm k).symm.eq, ← mul_assoc, (hproj k).isIdempotentElem.eq]
  simp_rw [condExpect_apply, hterm, ← Finset.sum_mul, hsum, one_mul]
/-- Classical automatic LTP (`L1209–1211`) in any commutative star-ordered $C^*$-algebra. -/
theorem obeysLTP_of_comm [PartialOrder N] [StarOrderedRing N] [IsMulCommutative N]
    (φ : N →ₚ[ℂ] ℂ) {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) {C : K → N} (hC : IsPartition C) : ObeysLTP φ A B C :=
  (obeysLTP_iff_condExpect hA hB hAB hC).mpr fun X _ ↦ by
    rw [condExpect_eq_self_of_commute hC fun k ↦ mul_comm' (C k) X]
/-- Proposition 11 (`\label{prop:CommLTP}`, `L1218–1231`): weak commutativity implies `ObeysLTP`. -/
theorem obeysLTP_of_isWeaklyCommuting [PartialOrder N] [StarOrderedRing N] {φ : N →ₚ[ℂ] ℂ}
    {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B)
    {C : K → N} (hC : IsPartition C) (hwcomm : IsWeaklyCommuting φ A B C) : ObeysLTP φ A B C := by
  classical
  rcases isPartition_iff.mp hC with ⟨hproj, -, hsum⟩; rw [obeysLTP_iff]; intro X hX
  let Cpos := ∑ k with φ (C k) ≠ 0, C k; let D := ∑ k with φ (C k) = 0, C k
  have hCD : Cpos + D = 1 := by
    dsimp [Cpos, D]; rwa [add_comm, Finset.sum_filter_add_sum_filter_not Finset.univ _]
  have hDX : φ (D * X) = 0 := (weaklyCommuting_zero_sum_mul_eq_zero hA hB hAB hC hwcomm X hX).1
  calc (∑ k with φ (C k) ≠ 0, φ (C k) * condProb φ (C k) X)
      = ∑ k with φ (C k) ≠ 0, φ (C k * X) := Finset.sum_congr rfl fun k hk ↦ by
          have hne := (Finset.mem_filter.mp hk).2
          rw [condProb_apply, mul_div_cancel₀ _ hne, mul_assoc,
            (isWeaklyCommuting_iff_jointAtom.mp hwcomm k hne X hX).eq, ← mul_assoc,
            (hproj k).isIdempotentElem.eq]
    _ = φ (Cpos * X) + φ (D * X) := by simp [Cpos, Finset.sum_mul, map_sum, hDX]
    _ = φ X := by rw [← map_add, ← add_mul, hCD, one_mul]
/-- Every commuting partition obeys the law of total probability. -/
theorem IsCommutingPartition.obeysLTP [PartialOrder N] [StarOrderedRing N] {A B : N}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) {C : K → N}
    (hC : IsPartition C) (hcomm : IsCommutingPartition A B C) (φ : N →ₚ[ℂ] ℂ) : ObeysLTP φ A B C :=
  obeysLTP_of_isWeaklyCommuting hA hB hAB hC (hcomm.isWeaklyCommuting φ)
private lemma forall_mem_jointAtomSet_iff {A B : N} {P : N → Prop} :
    (∀ X ∈ jointAtomSet A B, P X) ↔ ∀ ij : Fin 2 × Fin 2, P (jointAtom A B ij) := by
  simp only [mem_jointAtomSet_iff, forall_eq_or_imp, forall_eq, Prod.forall, Fin.forall_fin_two,
    Fin.isValue, jointAtom_00, jointAtom_01, jointAtom_10, jointAtom_11, and_assoc]
end GeneralAlgebraLTP

section CondExpectTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [Fintype K]
/-- Hilbert-Schmidt duality `Tr(ρ E(X)) = Tr(E(ρ) X)` (`L1239`) of `condExpect C` via cyclicity. -/
theorem trace_mul_condExpect (C : K → H →L[ℂ] H) (ρ X : H →L[ℂ] H) :
    (ρ * condExpect C X).toLinearMap.trace ℂ H = (condExpect C ρ * X).toLinearMap.trace ℂ H := by
  have hL : (ρ * condExpect C X).toLinearMap = ∑ k, (ρ * (C k * X * C k)).toLinearMap := by
    rw [condExpect_apply, Finset.mul_sum]; ext z; simp
  have hR : (condExpect C ρ * X).toLinearMap = ∑ k, ((C k * ρ * C k) * X).toLinearMap := by
    rw [condExpect_apply, Finset.sum_mul]; ext z; simp
  rw [hL, hR, map_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (ρ * (C k * X * C k)).toLinearMap = (ρ * C k * X).toLinearMap * (C k).toLinearMap by
        ext z; simp [mul_assoc],
    show ((C k * ρ * C k) * X).toLinearMap = (C k).toLinearMap * (ρ * C k * X).toLinearMap by
        ext z; simp [mul_assoc], LinearMap.trace_mul_comm]
end CondExpectTrace

section DiscreteFiniteLTP
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K : Type*} [Fintype K]
/-- Discrete-finite trace form of LTP (`\label{eq:LTPrho}`, `L1235–1239`). -/
theorem obeysLTP_densityState_iff_trace {ρ A B : H →L[ℂ] H} (hρ : 0 ≤ ρ) (hA : IsStarProjection A)
    (hB : IsStarProjection B) (hAB : Commute A B) {C : K → H →L[ℂ] H} (hC : IsPartition C) :
    ObeysLTP (densityState ρ hρ) A B C ↔ ∀ X ∈ jointAtomSet A B,
      (condExpect C ρ * X).toLinearMap.trace ℂ H = (ρ * X).toLinearMap.trace ℂ H :=
  (obeysLTP_iff_condExpect hA hB hAB hC).trans <| forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by
    rw [densityState_apply, densityState_apply, trace_mul_condExpect]
/-- Lemma 12: atomic discrete-finite LTP. -/
theorem obeysLTP_atomic_densityState_iff {ρ A B : H →L[ℂ] H} (hρ : 0 ≤ ρ)
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) {γ : K → H}
    (hC : IsPartition (fun k ↦ projVec (γ k))) :
    ObeysLTP (densityState ρ hρ) A B (fun k ↦ projVec (γ k)) ↔ ∀ X ∈ jointAtomSet A B,
      ∑ k, ⟪γ k, ρ (γ k)⟫_ℂ * ⟪γ k, X (γ k)⟫_ℂ = (ρ * X).toLinearMap.trace ℂ H := by
  rw [obeysLTP_densityState_iff_trace hρ hA hB hAB hC]
  refine forall_congr' fun X ↦ imp_congr_right fun _ ↦ ?_
  have hexp : (condExpect (fun k ↦ projVec (γ k)) ρ * X).toLinearMap =
      ∑ k, ⟪γ k, ρ (γ k)⟫_ℂ • (projVec (γ k) * X).toLinearMap := by
    rw [condExpect_apply, Finset.sum_mul]; simp_rw [projVec_mul_mul_projVec, smul_mul_assoc]
    ext z; simp
  rw [hexp, map_sum]; simp_rw [map_smul, smul_eq_mul, trace_projVec_mul]
end DiscreteFiniteLTP

section DiagPhaseInner
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂)
/-- Action of `diagPhaseOp b₁ b₂ θ` on computational basis amplitudes. -/
lemma inner_basis_diagPhaseOp (θ : Fin 2 × Fin 2 → ℝ) (i j : Fin 2) (v : H₁ ⊗[ℂ] H₂) :
    ⟪b₁ i ⊗ₜ[ℂ] b₂ j, diagPhaseOp b₁ b₂ θ v⟫_ℂ =
      Complex.exp (Complex.I * θ (i, j)) * ⟪b₁ i ⊗ₜ[ℂ] b₂ j, v⟫_ℂ := by
  rw [diagPhaseOp_def, sum_apply, inner_sum, Finset.sum_eq_single (i, j)]
  · rw [smul_apply, projVec_apply, inner_smul_right, inner_smul_right,
      ← twoQubitBasis_apply b₁ b₂ (i, j), (twoQubitBasis b₁ b₂).inner_eq_one, mul_one]
  · intro pq _ hpq; rw [smul_apply, projVec_apply, inner_smul_right, inner_smul_right,
      ← twoQubitBasis_apply b₁ b₂ (i, j), (twoQubitBasis b₁ b₂).inner_eq_zero hpq.symm]; simp
  · simp
private lemma inner_diagPhaseOp_eq (θ : Fin 2 × Fin 2 → ℝ) (u v : H₁ ⊗[ℂ] H₂) :
    ⟪diagPhaseOp b₁ b₂ θ u, diagPhaseOp b₁ b₂ θ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hexp (ij : Fin 2 × Fin 2) :
      star (Complex.exp (Complex.I * θ ij)) * Complex.exp (Complex.I * θ ij) = 1 := by
    simp [RCLike.star_def, Complex.conj_mul', Complex.norm_exp_I_mul_ofReal]
  let d (i j : Fin 2) := star ⟪b₁ i ⊗ₜ[ℂ] b₂ j, u⟫_ℂ * ⟪b₁ i ⊗ₜ[ℂ] b₂ j, v⟫_ℂ
  conv_lhs => rw [eq_twoQubitVec b₁ b₂ (diagPhaseOp b₁ b₂ θ u),
    eq_twoQubitVec b₁ b₂ (diagPhaseOp b₁ b₂ θ v), inner_twoQubitVec]
  conv_rhs => rw [eq_twoQubitVec b₁ b₂ u, eq_twoQubitVec b₁ b₂ v, inner_twoQubitVec]
  simp only [inner_basis_diagPhaseOp, star_mul']
  linear_combination d 0 0 * hexp (0, 0) + d 0 1 * hexp (0, 1) + d 1 0 * hexp (1, 0) +
    d 1 1 * hexp (1, 1)
end DiagPhaseInner

section TwoQubitLTPTheory
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂)
/-- Two-qubit diagonal form of LTP (`\label{eq:LTPrho22}`, `L1267–1273`): `diag(E(ρ)) = diag(ρ)`. -/
theorem obeysLTP_twoQubit_densityState_iff_diag {K : Type*} [Fintype K]
    {ρ : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hρ : 0 ≤ ρ)
    {C : K → (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hC : IsPartition C) :
    ObeysLTP (densityState ρ hρ) (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂) C ↔
      ∀ ij : Fin 2 × Fin 2, ⟪twoQubitBasis b₁ b₂ ij, condExpect C ρ (twoQubitBasis b₁ b₂ ij)⟫_ℂ =
        ⟪twoQubitBasis b₁ b₂ ij, ρ (twoQubitBasis b₁ b₂ ij)⟫_ℂ := by
  rw [obeysLTP_densityState_iff_trace hρ (isStarProjection_twoQubitLeftEvent b₁ b₂)
    (isStarProjection_twoQubitRightEvent b₁ b₂) (commute_twoQubitEvents b₁ b₂) hC,
    forall_mem_jointAtomSet_iff]; simp only [jointAtom_twoQubitEvents, trace_mul_projVec]
/-- Lemma 13, part 1: pure-state LTP. -/
theorem obeysLTP_twoQubit_pureState_iff {K : Type*} [Fintype K] (ψ : H₁ ⊗[ℂ] H₂)
    {C : K → (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hC : IsPartition C) :
    ObeysLTP (pureState ψ) (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂) C ↔
      ∀ i j : Fin 2, ∑ k, ‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, C k ψ⟫_ℂ‖ ^ 2 = ‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, ψ⟫_ℂ‖ ^ 2 := by
  rw [pureState_def, obeysLTP_twoQubit_densityState_iff_diag b₁ b₂ (projVec_nonneg ψ) hC,
    Prod.forall]; rcases isPartition_iff.mp hC with ⟨hproj, -, -⟩
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_; let e := twoQubitBasis b₁ b₂ (i, j)
  have hRHS : ⟪e, projVec ψ e⟫_ℂ = (‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, ψ⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [projVec_apply, inner_smul_right, ← inner_conj_symm ψ, RCLike.conj_mul]; simp [e]
  have hLHS : ⟪e, condExpect C (projVec ψ) e⟫_ℂ =
      ((∑ k, ‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, C k ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [condExpect_apply, sum_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : ⟪C k e, ψ⟫_ℂ = ⟪e, C k ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        (hproj k).isSelfAdjoint.star_eq]
    change ⟪e, C k (projVec ψ (C k e))⟫_ℂ = _
    rw [projVec_apply, map_smul, inner_smul_right, ← hck, ← inner_conj_symm ψ, hck, RCLike.conj_mul]
    simp [e]
  rw [hLHS, hRHS]; norm_cast
/-- Lemma 13, part 2: atomic density LTP. -/
theorem obeysLTP_twoQubit_atomic_densityState_iff {K : Type*} [Fintype K]
    {ρ : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hρ : 0 ≤ ρ) {γ : K → H₁ ⊗[ℂ] H₂}
    (hC : IsPartition (fun k ↦ projVec (γ k))) :
    ObeysLTP (densityState ρ hρ) (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂)
        (fun k ↦ projVec (γ k)) ↔ ∀ i j : Fin 2,
      ∑ k, ⟪γ k, ρ (γ k)⟫_ℂ * (‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, γ k⟫_ℂ‖ ^ 2 : ℂ) =
        ⟪b₁ i ⊗ₜ[ℂ] b₂ j, ρ (b₁ i ⊗ₜ[ℂ] b₂ j)⟫_ℂ := by
  rw [obeysLTP_atomic_densityState_iff hρ (isStarProjection_twoQubitLeftEvent b₁ b₂)
    (isStarProjection_twoQubitRightEvent b₁ b₂) (commute_twoQubitEvents b₁ b₂) hC,
    forall_mem_jointAtomSet_iff]
  simp only [Prod.forall, jointAtom_twoQubitEvents, inner_projVec_twoQubitBasis, trace_mul_projVec]
  simp only [twoQubitBasis_apply]
/-- Lemma 13, part 3: atomic pure-state LTP. -/
theorem obeysLTP_twoQubit_atomic_pureState_iff {K : Type*} [Fintype K] (ψ : H₁ ⊗[ℂ] H₂)
    {γ : K → H₁ ⊗[ℂ] H₂} (hC : IsPartition (fun k ↦ projVec (γ k))) :
    ObeysLTP (pureState ψ) (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂)
        (fun k ↦ projVec (γ k)) ↔ ∀ i j : Fin 2,
      ∑ k, ‖⟪ψ, γ k⟫_ℂ‖ ^ 2 * ‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, γ k⟫_ℂ‖ ^ 2 = ‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, ψ⟫_ℂ‖ ^ 2 := by
  rw [pureState_def, obeysLTP_twoQubit_atomic_densityState_iff b₁ b₂ (projVec_nonneg ψ) hC]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  have hq (k : K) : ⟪γ k, projVec ψ (γ k)⟫_ℂ = (‖⟪ψ, γ k⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [projVec_apply, inner_smul_right, ← inner_conj_symm (γ k) ψ, mul_comm, RCLike.conj_mul]; rfl
  have hrhs : ⟪b₁ i ⊗ₜ[ℂ] b₂ j, projVec ψ (b₁ i ⊗ₜ[ℂ] b₂ j)⟫_ℂ =
      (‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, ψ⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [projVec_apply, inner_smul_right, ← inner_conj_symm ψ, RCLike.conj_mul]; rfl
  simp_rw [hq, hrhs]; norm_cast
/-- Diagonal-unitary invariance of pure-state atomic LTP (`L1432`, `L1448–1449`). -/
theorem obeysLTP_twoQubit_diagPhaseOp_iff {K : Type*} [Fintype K] (θ : Fin 2 × Fin 2 → ℝ)
    (ψ : H₁ ⊗[ℂ] H₂) {γ : K → H₁ ⊗[ℂ] H₂} (hC : IsPartition (fun k ↦ projVec (γ k)))
    (hCV : IsPartition (fun k ↦ projVec (diagPhaseOp b₁ b₂ θ (γ k)))) :
    ObeysLTP (pureState (diagPhaseOp b₁ b₂ θ ψ)) (twoQubitLeftEvent b₁ b₂)
        (twoQubitRightEvent b₁ b₂) (fun k ↦ projVec (diagPhaseOp b₁ b₂ θ (γ k))) ↔
      ObeysLTP (pureState ψ) (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂)
        (fun k ↦ projVec (γ k)) := by
  rw [obeysLTP_twoQubit_atomic_pureState_iff b₁ b₂ _ hCV,
    obeysLTP_twoQubit_atomic_pureState_iff b₁ b₂ _ hC]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ by
    simp only [inner_diagPhaseOp_eq, inner_basis_diagPhaseOp, norm_mul,
      Complex.norm_exp_I_mul_ofReal, one_mul]
end TwoQubitLTPTheory

section Example1AndProductFamilies
private lemma norm_inv_sqrt2_ltp : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ = (Real.sqrt 2)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
private lemma sq_inv_sqrt2_ltp : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
private lemma inv_sqrt2_mul_self_complex :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, hs, one_div]
/-- Section 4.2 Example 1 vector family `\label{eq:CLTP}` (`L1336–1340`). -/
noncomputable def cltpVec : Fin 4 → TwoQubitSpace :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  fun | 0 => mkTwoQubitVec s 0 0 (Complex.I * s) | 1 => mkTwoQubitVec 0 (Complex.I * s) s 0
      | 2 => mkTwoQubitVec 0 (Complex.I * s) (-s) 0 | 3 => mkTwoQubitVec s 0 0 (-(Complex.I * s))
@[simp] lemma cltpVec_0 :
    cltpVec 0 = mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹) 0 0 (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) := by rfl
@[simp] lemma cltpVec_1 :
    cltpVec 1 = mkTwoQubitVec 0 (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹) 0 := by rfl
@[simp] lemma cltpVec_2 : cltpVec 2 =
    mkTwoQubitVec 0 (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) (-((Real.sqrt 2 : ℂ)⁻¹)) 0 := by rfl
@[simp] lemma cltpVec_3 : cltpVec 3 =
    mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹) 0 0 (-(Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) := by rfl
/-- `cltpVec` is an orthonormal 4-tuple (`L1343`). -/
theorem orthonormal_cltpVec : Orthonormal ℂ cltpVec := by
  refine orthonormal_fin4_of_upper (fun k ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases k <;> simp [norm_sq_twoQubitVec, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
      norm_num
  all_goals simp only [cltpVec_0, cltpVec_1, cltpVec_2, cltpVec_3, mkTwoQubitVec_def,
    inner_twoQubitVec]; apply Complex.ext <;> simp
/-- `cltpVec` defines an atomic partition (`L1343`). -/
theorem isAtomicPartition_cltpVec : IsAtomicPartition (fun k ↦ projVec (cltpVec k)) :=
  isAtomicPartition_of_orthonormal_fin4 orthonormal_cltpVec
/-- `probDet = ±1/4`, non-decomposability, and non-commutativity of `cltpVec` (`L1346–1349`). -/
theorem cltpVec_properties (k : Fin 4) :
    (probDet stdQubitBasis stdQubitBasis (cltpVec k) =
        if k = 0 ∨ k = 3 then 1 / 4 else -(1 / 4)) ∧
      ¬ TensorProduct.IsDecomposable ℂ (cltpVec k) ∧
      ¬ Commute stdEventA (projVec (cltpVec k)) ∧ ¬ Commute stdEventB (projVec (cltpVec k)) := by
  have hnc {E : TwoQubitSpace →L[ℂ] TwoQubitSpace} (hE : IsSelfAdjoint E) {u v γ : TwoQubitSpace}
      (hu : E u = u) (hv : E v = 0) (hu0 : ⟪u, γ⟫_ℂ ≠ 0) (hv0 : ⟪v, γ⟫_ℂ ≠ 0) :
      ¬ Commute E (projVec γ) := fun hc ↦ by
    have h : ⟪v, E (projVec γ u)⟫_ℂ = ⟪v, projVec γ (E u)⟫_ℂ :=
      congrArg (⟪v, ·⟫_ℂ) (congrArg (fun T : TwoQubitSpace →L[ℂ] TwoQubitSpace ↦ T u) hc.eq)
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hE.star_eq,
      hv, inner_zero_left, hu, projVec_apply, inner_smul_right] at h
    exact (mul_eq_zero.mp h.symm).elim (hu0 ∘ inner_eq_zero_symm.mp) hv0
  have ho01 : ⟪stdQubitBasis 0, stdQubitBasis 1⟫_ℂ = 0 := stdQubitBasis.inner_eq_zero (by decide)
  have ho10 : ⟪stdQubitBasis 1, stdQubitBasis 0⟫_ℂ = 0 := stdQubitBasis.inner_eq_zero (by decide)
  have hA (j : Fin 2) : stdEventA (stdQubitBasis 0 ⊗ₜ stdQubitBasis j) =
      stdQubitBasis 0 ⊗ₜ stdQubitBasis j ∧ stdEventA (stdQubitBasis 1 ⊗ₜ stdQubitBasis j) = 0 := by
    fin_cases j <;> simp [stdEventA_def, twoQubitLeftEvent_eq_sum, projVec_apply,
      TensorProduct.inner_tmul, ho01, ho10]
  have hB (i : Fin 2) : stdEventB (stdQubitBasis i ⊗ₜ stdQubitBasis 0) =
      stdQubitBasis i ⊗ₜ stdQubitBasis 0 ∧ stdEventB (stdQubitBasis i ⊗ₜ stdQubitBasis 1) = 0 := by
    fin_cases i <;> simp [stdEventB_def, twoQubitRightEvent_eq_sum, projVec_apply,
      TensorProduct.inner_tmul, ho01, ho10]
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hAsa := isStarProjection_stdEventA.isSelfAdjoint
  have hBsa := isStarProjection_stdEventB.isSelfAdjoint
  refine ⟨?_, ?_, ?_⟩
  · fin_cases k <;> simp [probDet_twoQubitVec, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
      norm_num
  · rw [isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cltpVec_0, cltpVec_1,
      cltpVec_2, cltpVec_3, mkTwoQubitVec_def, ampDet_twoQubitVec] <;>
      (intro h; have := congrArg Complex.im h
       simp [mul_assoc, mul_left_comm, inv_sqrt2_mul_self_complex] at this)
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨hnc hAsa (hA 0).1 (hA 1).2 (by simp [hs0]) (by simp [hs0, Complex.I_ne_zero]),
        hnc hBsa (hB 0).1 (hB 1).2 (by simp [hs0]) (by simp [hs0, Complex.I_ne_zero])⟩
    · exact ⟨hnc hAsa (hA 1).1 (hA 0).2 (by simp [hs0, Complex.I_ne_zero]) (by simp [hs0]),
        hnc hBsa (hB 1).1 (hB 0).2 (by simp [hs0]) (by simp [hs0, Complex.I_ne_zero])⟩
    · exact ⟨hnc hAsa (hA 1).1 (hA 0).2 (by simp [hs0, Complex.I_ne_zero]) (by simp [hs0]),
        hnc hBsa (hB 1).1 (hB 0).2 (by simp [hs0]) (by simp [hs0, Complex.I_ne_zero])⟩
    · exact ⟨hnc hAsa (hA 0).1 (hA 1).2 (by simp [hs0]) (by simp [hs0, Complex.I_ne_zero]),
        hnc hBsa (hB 0).1 (hB 1).2 (by simp [hs0]) (by simp [hs0, Complex.I_ne_zero])⟩
/-- Two-parameter state family `(a|00⟩ + b|01⟩ + b|10⟩ + a|11⟩) / √2`. -/
noncomputable def cltpStateFamilyVec (a b : ℂ) : TwoQubitSpace :=
  mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹ * a) ((Real.sqrt 2 : ℂ)⁻¹ * b)
    ((Real.sqrt 2 : ℂ)⁻¹ * b) ((Real.sqrt 2 : ℂ)⁻¹ * a)
lemma cltpStateFamilyVec_def (a b : ℂ) : cltpStateFamilyVec a b =
    mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹ * a) ((Real.sqrt 2 : ℂ)⁻¹ * b)
      ((Real.sqrt 2 : ℂ)⁻¹ * b) ((Real.sqrt 2 : ℂ)⁻¹ * a) := by rfl
/-- Separability criterion `IsSeparablePureState ↔ a² = b²` (`L1357–1358`). -/
theorem isSeparablePureState_cltpStateFamilyVec_iff (a b : ℂ) :
    IsSeparablePureState (cltpStateFamilyVec a b) ↔ a ^ 2 = b ^ 2 := by
  rw [isSeparablePureState_iff, isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis,
    cltpStateFamilyVec_def, mkTwoQubitVec_def, ampDet_twoQubitVec,
    show (Real.sqrt 2 : ℂ)⁻¹ * a * ((Real.sqrt 2 : ℂ)⁻¹ * a) -
      (Real.sqrt 2 : ℂ)⁻¹ * b * ((Real.sqrt 2 : ℂ)⁻¹ * b) =
      ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (a ^ 2 - b ^ 2) by ring,
    inv_sqrt2_mul_self_complex, mul_eq_zero, sub_eq_zero]; norm_num
/-- Unit norm (`L1356`) and `Δ = (‖a‖² - ‖b‖²) / 4` (`L1360`) of `cltpStateFamilyVec`. -/
theorem cltpStateFamilyVec_norm_and_corrDelta {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ‖cltpStateFamilyVec a b‖ = 1 ∧ corrDelta (pureState (cltpStateFamilyVec a b))
      stdEventA stdEventB = (((‖a‖ ^ 2 - ‖b‖ ^ 2) / 4 : ℝ) : ℂ) := by
  have hn : ‖cltpStateFamilyVec a b‖ = 1 := by
    have hsq : ‖cltpStateFamilyVec a b‖ ^ 2 = 1 := by
      rw [cltpStateFamilyVec_def, mkTwoQubitVec_def, norm_sq_twoQubitVec]
      simp only [norm_mul, mul_pow, norm_inv_sqrt2_ltp, sq_inv_sqrt2_ltp]; linarith
    nlinarith [norm_nonneg (cltpStateFamilyVec a b)]
  refine ⟨hn, ?_⟩
  rw [stdEventA_def, stdEventB_def, corrDelta_twoQubit_pureState stdQubitBasis stdQubitBasis hn,
    cltpStateFamilyVec_def, mkTwoQubitVec_def, probDet_twoQubitVec]; congr 1
  simp only [norm_mul, mul_pow, norm_inv_sqrt2_ltp, sq_inv_sqrt2_ltp]; nlinarith
/-- For all `a, b ∈ ℂ`, `cltpVec` obeys LTP in `pureState (cltpStateFamilyVec a b)` (`L1361`). -/
theorem obeysLTP_cltpStateFamilyVec (a b : ℂ) :
    ObeysLTP (pureState (cltpStateFamilyVec a b)) stdEventA stdEventB
      (fun k ↦ projVec (cltpVec k)) := by
  rw [stdEventA_def, stdEventB_def, obeysLTP_twoQubit_atomic_pureState_iff stdQubitBasis
    stdQubitBasis _ (isAtomicPartition_iff.mp isAtomicPartition_cltpVec).1]
  have hs6 : (Real.sqrt 2)⁻¹ ^ 6 = (1 / 8 : ℝ) := by
    linear_combination ((Real.sqrt 2)⁻¹ ^ 4 + (Real.sqrt 2)⁻¹ ^ 2 / 2 + 1 / 4) * sq_inv_sqrt2_ltp
  intro i j; rw [Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> (
    simp only [Fin.zero_eta, Fin.mk_one, cltpStateFamilyVec_def, cltpVec_0, cltpVec_1, cltpVec_2,
      cltpVec_3, mkTwoQubitVec_def, inner_twoQubitVec, inner_basis_twoQubitVec_00,
      inner_basis_twoQubitVec_01, inner_basis_twoQubitVec_10, inner_basis_twoQubitVec_11,
      ← Complex.ofReal_inv, Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, Complex.zero_im]
    ring_nf; rw [hs6, sq_inv_sqrt2_ltp]; ring)
/-- `cltpVec` is never a CCS of `stdEventA` and `stdEventB` in any quantum state `φ` (`L1344`). -/
theorem not_isCCS_cltpVec {φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ}
    (hφ : IsQuantumState φ) : ¬ IsCCS φ stdEventA stdEventB (fun k ↦ projVec (cltpVec k)) := by
  rw [stdEventA_def, stdEventB_def,
    isCCS_twoQubit_atomic_iff_probDet stdQubitBasis stdQubitBasis orthonormal_cltpVec.1]
  rintro ⟨hpart, hscr⟩
  have hex : ∃ k : Fin 4, φ (projVec (cltpVec k)) ≠ 0 := by
    by_contra! hall; have h1 : φ (∑ k, projVec (cltpVec k)) = 0 := by simp [map_sum, hall]
    rw [(isPartition_iff.mp hpart).2.2, isQuantumState_iff.mp hφ] at h1; exact one_ne_zero h1
  rcases hex with ⟨k, hk⟩; have hp := hscr k hk; rw [(cltpVec_properties k).1] at hp
  split_ifs at hp <;> norm_num at hp
/-- Concrete correlated state `(|00⟩ + |11⟩ + |01⟩/√2 + |10⟩/√2) / √3`. -/
noncomputable def cltpStateVec : TwoQubitSpace :=
  cltpStateFamilyVec (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3))
lemma cltpStateVec_def :
    cltpStateVec = cltpStateFamilyVec (Real.sqrt (2 / 3)) (Real.sqrt (1 / 3)) := by rfl
/-- `cltpStateVec` has unit norm, `corrDelta = 1/12`, is correlated, obeys LTP for `cltpVec`, yet
`cltpVec` fails screening-off (`¬ IsCCS`), witnessing logical independence (`L1330–1370`). -/
theorem cltpStateVec_properties :
    ‖cltpStateVec‖ = 1 ∧ corrDelta (pureState cltpStateVec) stdEventA stdEventB = (1 / 12 : ℂ) ∧
      IsCorrelated (pureState cltpStateVec) stdEventA stdEventB ∧
      ObeysLTP (pureState cltpStateVec) stdEventA stdEventB (fun k ↦ projVec (cltpVec k)) ∧
      ¬ IsCCS (pureState cltpStateVec) stdEventA stdEventB (fun k ↦ projVec (cltpVec k)) := by
  have hp : ‖(Real.sqrt (2 / 3) : ℂ)‖ ^ 2 + ‖(Real.sqrt (1 / 3) : ℂ)‖ ^ 2 = 1 := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  rcases cltpStateFamilyVec_norm_and_corrDelta hp with ⟨hn, hc⟩
  have hcd : corrDelta (pureState cltpStateVec) stdEventA stdEventB = (1 / 12 : ℂ) := by
    rw [cltpStateVec_def, hc]; simp only [Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
  exact ⟨hn, hcd, by rw [isCorrelated_iff_corrDelta_ne_zero, hcd]; norm_num,
    obeysLTP_cltpStateFamilyVec _ _, not_isCCS_cltpVec (isQuantumState_pureState hn)⟩
/-- Refutation of Table 1 row 1 (`L2100`, `{A, A^\perp}` unqualified `deterministic: yes`):
in `pureState cltpStateVec` (`a = √(2/3)`, `b = √(1/3)`), `condProb` of `B` given `A` equals
`2 / 3 ∉ {0, 1}`, so `binaryEventPartition stdEventA` is an indeterministic CCS. -/
theorem not_isDeterministicCCS_binary_cltpStateVec :
    IsCCS (pureState cltpStateVec) stdEventA stdEventB (binaryEventPartition stdEventA) ∧
      condProb (pureState cltpStateVec) stdEventA stdEventB = (2 / 3 : ℂ) ∧
      ¬ IsDeterministicCCS (pureState cltpStateVec) stdEventA stdEventB
        (binaryEventPartition stdEventA) := by
  have hwt := isWeaklyTrivialCCS_binary_left (N := TwoQubitSpace →L[ℂ] TwoQubitSpace)
    (B := stdEventB) isStarProjection_stdEventA
  have hccs := (isWeaklyTrivialCCS_iff.mp hwt).2 _
    (isQuantumState_pureState cltpStateVec_properties.1)
  have hreAB : ((‖((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (2 / 3) : ℝ))‖ : ℂ) ^ 2) = (1 / 3 : ℂ) := by
    have hs23 : ‖((Real.sqrt (2 / 3) : ℝ) : ℂ)‖ ^ 2 = 2 / 3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hreal : ‖((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (2 / 3) : ℝ))‖ ^ 2 = (1 / 3 : ℝ) := by
      rw [norm_mul, mul_pow, norm_inv_sqrt2_ltp, sq_inv_sqrt2_ltp, hs23]; norm_num
    rw [← Complex.ofReal_pow, hreal]; norm_num
  have hre13 : ((‖((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (1 / 3) : ℝ))‖ : ℂ) ^ 2) = (1 / 6 : ℂ) := by
    have hs13 : ‖((Real.sqrt (1 / 3) : ℝ) : ℂ)‖ ^ 2 = 1 / 3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hreal : ‖((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (1 / 3) : ℝ))‖ ^ 2 = (1 / 6 : ℝ) := by
      rw [norm_mul, mul_pow, norm_inv_sqrt2_ltp, sq_inv_sqrt2_ltp, hs13]; norm_num
    rw [← Complex.ofReal_pow, hreal]; norm_num
  have hAB : pureState cltpStateVec (stdEventA * stdEventB) = (1 / 3 : ℂ) := by
    rw [← jointAtom_00, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents, pureState_apply,
      inner_projVec_twoQubitBasis, cltpStateVec_def, cltpStateFamilyVec_def, mkTwoQubitVec_def,
      inner_basis_twoQubitVec_00, hreAB]
  have hA : pureState cltpStateVec stdEventA = (1 / 2 : ℂ) := by
    rw [pureState_apply, stdEventA_def, inner_twoQubitLeftEvent, cltpStateVec_def,
      cltpStateFamilyVec_def, mkTwoQubitVec_def, inner_basis_twoQubitVec_00,
      inner_basis_twoQubitVec_01, hreAB, hre13]
    norm_num
  have hcp : condProb (pureState cltpStateVec) stdEventA stdEventB = (2 / 3 : ℂ) := by
    rw [condProb_apply, mul_assoc, ← commute_stdEvents.eq, ← mul_assoc,
      isStarProjection_stdEventA.isIdempotentElem.eq, hAB, hA]
    norm_num
  refine ⟨hccs, hcp, fun hdet ↦ ?_⟩
  have hB := (isDeterministicCCS_iff.mp hdet 0 (by rw [binaryEventPartition_zero, hA]; norm_num)).2
  rw [binaryEventPartition_zero, hcp] at hB
  norm_num at hB
/-- `ccsClassVec` (`\label{eq:CCSclass}`, `L1375`) obeys LTP for every functional `φ`. -/
theorem obeysLTP_ccsClassVec (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ) :
    ObeysLTP φ stdEventA stdEventB (fun k ↦ projVec (ccsClassVec k)) := by
  have hpart := (isAtomicPartition_iff.mp isAtomicPartition_ccsClassVec).1
  have hcomm : IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsClassVec k)) := by
    rw [isCommutingPartition_iff, stdEventA_def, stdEventB_def]; intro k
    rw [commute_twoQubitEvents_projVec_iff]; intro ⟨i, j⟩ ⟨p, q⟩ hne
    fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
      first | exact absurd rfl hne | simp
  exact hcomm.obeysLTP isStarProjection_stdEventA isStarProjection_stdEventB commute_stdEvents
    hpart φ
/-- Complete LTP characterization for `ccsGaborVec`. -/
theorem obeysLTP_ccsGaborVec_iff_uniform {φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ}
    (hφ : IsQuantumState φ) : ObeysLTP φ stdEventA stdEventB (fun k ↦ projVec (ccsGaborVec k)) ↔
      ∀ ij : Fin 2 × Fin 2, φ (jointAtom stdEventA stdEventB ij) = (1 / 4 : ℂ) := by
  have hpart := (isAtomicPartition_iff.mp isAtomicPartition_ccsGaborVec).1
  rw [obeysLTP_iff_condExpect isStarProjection_stdEventA isStarProjection_stdEventB
    commute_stdEvents hpart, forall_mem_jointAtomSet_iff]; refine forall_congr' fun ij ↦ ?_
  have hexp : condExpect (fun k ↦ projVec (ccsGaborVec k)) (jointAtom stdEventA stdEventB ij) =
      (1 / 4 : ℂ) • (1 : TwoQubitSpace →L[ℂ] TwoQubitSpace) := by
    rw [stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents, condExpect_apply]
    have hterm (k : Fin 4) :
        projVec (ccsGaborVec k) * projVec (twoQubitBasis stdQubitBasis stdQubitBasis ij) *
          projVec (ccsGaborVec k) = (1 / 4 : ℂ) • projVec (ccsGaborVec k) := by
      rw [projVec_mul_mul_projVec, inner_projVec_twoQubitBasis]; congr 1; rcases ij with ⟨i, j⟩
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
    simp_rw [hterm, ← Finset.smul_sum, (isPartition_iff.mp hpart).2.2]
  rw [hexp, map_smul, smul_eq_mul, isQuantumState_iff.mp hφ, mul_one, eq_comm]
/-- If `ccsGaborVec` obeys LTP in state `φ`, then `¬ IsCorrelated φ stdEventA stdEventB`. -/
theorem not_isCorrelated_of_obeysLTP_ccsGaborVec
    {φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ)
    (hltp : ObeysLTP φ stdEventA stdEventB (fun k ↦ projVec (ccsGaborVec k))) :
    ¬ IsCorrelated φ stdEventA stdEventB := by
  have hunif := (obeysLTP_ccsGaborVec_iff_uniform hφ).mp hltp
  rw [isCorrelated_iff_corrDelta_ne_zero, not_not, corrDelta_eq_balanced hφ,
    ← jointAtom_00 stdEventA stdEventB, ← jointAtom_11 stdEventA stdEventB,
    ← jointAtom_01 stdEventA stdEventB, ← jointAtom_10 stdEventA stdEventB,
    hunif (0, 0), hunif (1, 1), hunif (0, 1), hunif (1, 0)]; norm_num
/-- `ccsGaborVec` violates LTP in `bell0Vec` (`L1312`). -/
theorem not_obeysLTP_bell0Vec_ccsGaborVec :
    ¬ ObeysLTP (pureState bell0Vec) stdEventA stdEventB (fun k ↦ projVec (ccsGaborVec k)) :=
  fun hltp ↦ not_isCorrelated_of_obeysLTP_ccsGaborVec (isQuantumState_pureState norm_bell0Vec) hltp
    (by rw [isCorrelated_iff_corrDelta_ne_zero, stdEventA_def, stdEventB_def,
          corrDelta_twoQubit_pureState stdQubitBasis stdQubitBasis norm_bell0Vec, bell0Vec_def,
          mkTwoQubitVec_def, probDet_twoQubitVec]
        simp only [norm_zero, norm_inv_sqrt2_ltp, sq_inv_sqrt2_ltp]; norm_num)
end Example1AndProductFamilies

end Papers.arxiv_2411_05468
