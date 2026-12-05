module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v1),
   https://arxiv.org/abs/2407.19536v1, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Papers.arxiv_2407_19536.UnitaryProperties
public import Papers.arxiv_2407_19536.SeriesAndKraus
public import Papers.arxiv_2407_19536.KrausReduction
public import Papers.arxiv_2407_19536.QuantumChannelNorms
public import Papers.arxiv_2407_19536.QuantumChannels
public import Papers.arxiv_2407_19536.QuantumCircuits

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Unitary Channel Reduction and Quantum Circuit Applications

This module formalizes the remaining channel-reduction and quantum-circuit applications of the
paper using standard Lean axioms:

1. Proposition 11 (`pr:12`): reduction of unitary quantum channels `ofLinearIsometryEquiv Ω` and
   `ofLinearIsometryEquiv U` always exists and equals `krausChannel U Ω`.
2. The explicit multiqubit circuit of Figure 7 (`FIG7.pdf`, `fig:7`), proving `fig7Circuit_apply`,
   orthonormality of `fig7CtrlKet`, no unitary collapse, the partial-trace incoherent-mixture
   corollary, and an explicit `N = 1`, `S = ℂ²` Hadamard/SWAP example.
3. The Pauli-`Z` non-selective measurement protocol (lines 2901-2910) and `(5.2)` (`eq:2.18a`) for
   general quantum channels (`channelAmbientStep`).

## Source correspondence

* `paper.v2.tex` Section 4.2: Proposition 11 (`pr:12`, lines 2526-2633).
* `paper.v2.tex` Section 5 (`sec:4`): Figure 7 (`FIG7.pdf`, `fig:7`, lines 2840-2863),
  non-selective `Z`-measurement protocol (lines 2901-2910), and `(5.2)` (`eq:2.18a`, lines
  2916-2923), `arXiv:2407.19536v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct
open Filter Topology

section UnitaryChannelReduction

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

omit [CompleteSpace H] [FiniteDimensional ℂ H] [CompleteSpace F] [FiniteDimensional ℂ F] in
private lemma loopFullMap_toCLM (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (loopFullMap U Ω).toContinuousLinearMap =
      (U : H →L[ℂ] F) ∘L (H₁.subtypeL ∘L (Ω : F₁ →L[ℂ] H₁)) := by ext x; simp

/-- For unitary channels `T = superop U`, `T₀₀ = superop U₀₀`. -/
theorem channelBlock00_ofLinearIsometryEquiv (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U : H ≃ₗᵢ[ℂ] F) :
    channelBlock00 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U) =
      superop (block00 U H₁ F₁) := by
  rw [channelBlock00_def, projSub_def, embedSub_toCP, QuantumChannel.ofLinearIsometryEquiv_toCP,
    ← superop_comp, ← superop_comp, ← block00_def]

/-- For unitary channels `T = superop U`, `T₁₀ = superop U₁₀`. -/
theorem channelBlock10_ofLinearIsometryEquiv (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U : H ≃ₗᵢ[ℂ] F) :
    channelBlock10 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U) =
      superop (block10 U H₁ F₁) := by
  rw [channelBlock10_def, projSub_def, embedSub_toCP, QuantumChannel.ofLinearIsometryEquiv_toCP,
    ← superop_comp, ← superop_comp, ← block10_def]

/-- For unitary channels `T = superop U` and `R = superop Ω`, `T̃₀₁ = superop Ũ₀₁`. -/
theorem channelLoop01_ofLinearIsometryEquiv {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    channelLoop01 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) =
      superop (block01 U Ω) := by
  rw [channelLoop01_def, projSub_def, embedSub_toCP, QuantumChannel.ofLinearIsometryEquiv_toCP,
    QuantumChannel.ofLinearIsometryEquiv_toCP, ← superop_comp, ← superop_comp, ← superop_comp,
    ← loopFullMap_toCLM, ← block01_def]

/-- For unitary channels `T = superop U` and `R = superop Ω`, `T̃₁₁ = superop Ũ₁₁`. -/
theorem channelLoop11_ofLinearIsometryEquiv {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    channelLoop11 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) =
      superop (block11 U Ω) := by
  rw [channelLoop11_def, projSub_def, embedSub_toCP, QuantumChannel.ofLinearIsometryEquiv_toCP,
    QuantumChannel.ofLinearIsometryEquiv_toCP, ← superop_comp, ← superop_comp, ← superop_comp,
    ← loopFullMap_toCLM, ← loopOp_def, ← block11_def]

/-- For unitary channels `T = superop U` and `R = superop Ω`,
`channelIter1 ... k = superop (Ũ₁₁^k U₁₀)`. -/
theorem channelIter1_ofLinearIsometryEquiv {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) :
    channelIter1 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) k =
      superop ((block11 U Ω ^ k) ∘L block10 U H₁ F₁) := by
  induction k with
  | zero =>
    rw [channelIter1_zero, channelBlock10_ofLinearIsometryEquiv, pow_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  | succ k ih =>
    rw [channelIter1_succ, ih, channelLoop11_ofLinearIsometryEquiv, ← superop_comp,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, ← pow_succ']

/-- Pure-state internal iterate formula: `σ₁^{(k+1)}(|ψ₀⟩⟨ψ₀|) = |φ₁^{(k+1)}⟩⟨φ₁^{(k+1)}|`. -/
theorem channelIter1_ofLinearIsometryEquiv_rankOne {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    channelIter1 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) k (InnerProductSpace.rankOne ℂ ψ₀ ψ₀) =
      InnerProductSpace.rankOne ℂ (iterPhi1 U Ω k ψ₀) (iterPhi1 U Ω k ψ₀) := by
  rw [channelIter1_ofLinearIsometryEquiv, superop_rankOne, iterPhi1_eq_pow]

/-- Trace norm of the pure-state internal iterate: `‖σ₁^{(k+1)}(|ψ₀⟩⟨ψ₀|)‖_t = ‖φ₁^{(k+1)}‖^2`. -/
theorem posTraceNorm_channelIter1_ofLinearIsometryEquiv_rankOne {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    posTraceNorm (channelIter1 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) k (InnerProductSpace.rankOne ℂ ψ₀ ψ₀)) =
      ‖iterPhi1 U Ω k ψ₀‖ ^ 2 := by
  rw [channelIter1_ofLinearIsometryEquiv_rankOne, posTraceNorm_rankOne_self]

/-- For unitary channels `T = superop U` and `R = superop Ω`,
`channelIter0 ... k = superop (krausOp U Ω k)`. -/
theorem channelIter0_ofLinearIsometryEquiv {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) :
    channelIter0 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) k = superop (krausOp U Ω k) := by
  cases k with
  | zero => rw [channelIter0_zero, channelBlock00_ofLinearIsometryEquiv, krausOp_zero]
  | succ k =>
    rw [channelIter0_succ, channelLoop01_ofLinearIsometryEquiv,
      channelIter1_ofLinearIsometryEquiv, ← superop_comp, krausOp_succ]

/-- Pointwise external iterate formula `σ₀^{(k+1)}(ρ₀) = superop (A_{k+1}) ρ₀`. -/
theorem channelIter0_ofLinearIsometryEquiv_apply {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelIter0 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) k ρ₀ = superop (krausOp U Ω k) ρ₀ := by
  rw [channelIter0_ofLinearIsometryEquiv]

/-- Pure-state external iterate formula: `σ₀^{(k+1)}(|ψ₀⟩⟨ψ₀|) = |φ₀^{(k+1)}⟩⟨φ₀^{(k+1)}|`. -/
theorem channelIter0_ofLinearIsometryEquiv_rankOne {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    channelIter0 H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) k (InnerProductSpace.rankOne ℂ ψ₀ ψ₀) =
      InnerProductSpace.rankOne ℂ (iterPhi0 U Ω k ψ₀) (iterPhi0 U Ω k ψ₀) := by
  rw [channelIter0_ofLinearIsometryEquiv_apply, superop_rankOne, krausOp_apply_eq_iterPhi0]

/-- Proposition 11 (`pr:12`), existence: the reduction of unitary quantum channels
`ofLinearIsometryEquiv Ω` and `ofLinearIsometryEquiv U` always converges. -/
theorem unitaryChannelReduction_converges {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    ChannelConverges H₁ F₁ (QuantumChannel.ofLinearIsometryEquiv U)
      (QuantumChannel.ofLinearIsometryEquiv Ω) := by
  rw [channelConverges_iff]; intro ρ₀ hρ₀
  rcases ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ₀) with ⟨m, u, rfl⟩
  have hterm (i : Fin m) : Summable fun n : ℕ ↦ ‖iterPhi1 U Ω n (u i)‖ ^ 2 := by
    have hnorm : Summable fun n : ℕ ↦ ‖iterPhi1 U Ω n (u i)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ (iterPhi1_eq_pow U Ω n (u i) ▸ ContinuousLinearMap.le_opNorm _ (u i)))
        ((summable_norm_block11_pow_comp_block10 U Ω).mul_right ‖u i‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hnorm.mul_left ‖u i‖)
    have hbd_sq : ‖iterPhi1 U Ω n (u i)‖ ^ 2 ≤ ‖u i‖ ^ 2 := by
      have h := norm_sq_eq_sum_iterPhi0_add_iterPhi1 U Ω n (u i)
      linarith [Finset.sum_nonneg (s := Finset.range (n + 1)) fun j _ ↦
        sq_nonneg ‖iterPhi0 U Ω j (u i)‖]
    have hbd : ‖iterPhi1 U Ω n (u i)‖ ≤ ‖u i‖ := by
      nlinarith [norm_nonneg (iterPhi1 U Ω n (u i)), norm_nonneg (u i)]
    rw [sq]; exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  refine (summable_sum (s := Finset.univ) fun i _ ↦ hterm i).congr fun n ↦ ?_
  rw [map_sum, posTraceNorm_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (posTraceNorm_channelIter1_ofLinearIsometryEquiv_rankOne U Ω n (u i)).symm

/-- Proposition 11 (`pr:12`), equality: the reduction of unitary quantum channels
`ofLinearIsometryEquiv Ω` and `ofLinearIsometryEquiv U` equals `krausChannel U Ω`. -/
theorem channelReduction_unitary_eq_krausChannel {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U : H ≃ₗᵢ[ℂ] F) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    channelReduction (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv Ω) (unitaryChannelReduction_converges U Ω) =
      krausChannel U Ω := by
  ext ρ₀
  simp only [channelReduction_apply, krausChannel_apply, channelIter0_ofLinearIsometryEquiv_apply]

end UnitaryChannelReduction

section Fig7MultiqubitCircuit

section BasisAndSplits

/-- Initial multiqubit control ket `|0, 1, ..., 1⟩` on `N + 1` qubits. -/
noncomputable def initKet (N : ℕ) : EuclideanSpace ℂ (Fin (N + 1) → Fin 2) :=
  EuclideanSpace.single (fun i ↦ if i = 0 then (0 : Fin 2) else 1) 1

/-- Definitional equality for `initKet N`. -/
theorem initKet_def (N : ℕ) : initKet N =
    EuclideanSpace.single (fun i : Fin (N + 1) ↦ if i = 0 then (0 : Fin 2) else 1) 1 := by rfl

/-- `n`-th stopped control ket `|1^n, 0^{N+1-n}⟩` produced by the Figure 7 circuit. -/
noncomputable def fig7CtrlKet (N : ℕ) (n : Fin (N + 1)) :
    EuclideanSpace ℂ (Fin (N + 1) → Fin 2) :=
  EuclideanSpace.single (fun i ↦ if (i : ℕ) < n then (1 : Fin 2) else 0) 1

/-- Definitional equality for `fig7CtrlKet N n`. -/
theorem fig7CtrlKet_def (N : ℕ) (n : Fin (N + 1)) : fig7CtrlKet N n =
    EuclideanSpace.single (fun i : Fin (N + 1) ↦ if (i : ℕ) < n then (1 : Fin 2) else 0) 1 := by
  rfl

/-- All-ones control ket `|1^{N+1}⟩` carrying the unstopped tail component `φ₁^{(N+1)}`. -/
noncomputable def fig7AllOnesKet (N : ℕ) : EuclideanSpace ℂ (Fin (N + 1) → Fin 2) :=
  EuclideanSpace.single (fun _ ↦ (1 : Fin 2)) 1

/-- Definitional equality for `fig7AllOnesKet N`. -/
theorem fig7AllOnesKet_def (N : ℕ) :
    fig7AllOnesKet N = EuclideanSpace.single (fun _ : Fin (N + 1) ↦ (1 : Fin 2)) 1 := by rfl

/-- The Figure 7 output control states `{fig7CtrlKet N n}` are orthonormal. -/
theorem orthonormal_fig7CtrlKet (N : ℕ) : Orthonormal ℂ (fig7CtrlKet N) := by
  rw [orthonormal_iff_ite]; intro n m
  rw [fig7CtrlKet_def, fig7CtrlKet_def, EuclideanSpace.inner_single_left]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hne : (fun i : Fin (N + 1) ↦ if i < n then (1 : Fin 2) else 0) ≠
        (fun i : Fin (N + 1) ↦ if i < m then (1 : Fin 2) else 0) := by
      intro heq; rcases lt_or_gt_of_ne hnm with hlt | hlt
      · have hval := congrFun heq n; simp [hlt] at hval
      · have hval := congrFun heq m; simp [hlt] at hval
    simp [hnm, hne]

/-- Every `fig7CtrlKet N n` is orthogonal to `fig7AllOnesKet N`. -/
theorem inner_fig7CtrlKet_fig7AllOnesKet (N : ℕ) (n : Fin (N + 1)) :
    ⟪fig7CtrlKet N n, fig7AllOnesKet N⟫_ℂ = 0 := by
  rw [fig7CtrlKet_def, fig7AllOnesKet_def, EuclideanSpace.inner_single_left]
  have hne : (fun i : Fin (N + 1) ↦ if i < n then (1 : Fin 2) else 0) ≠
      (fun _ : Fin (N + 1) ↦ (1 : Fin 2)) := by
    intro heq; have hval := congrFun heq ⟨N, Nat.lt_succ_self N⟩
    have hn : ¬ ((⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) < n) :=
      Nat.not_lt.mpr (Nat.lt_succ_iff.mp n.isLt)
    simp [hn] at hval
  simp [hne]

private lemma congrIsometry_tmul {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : E ≃ₗᵢ[ℂ] G) (g : F ≃ₗᵢ[ℂ] H) (x : E) (y : F) :
    TensorProduct.congrIsometry f g (x ⊗ₜ[ℂ] y) = f x ⊗ₜ[ℂ] g y := by
  rw [TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]; rfl

private lemma assocIsometry_tmul {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (x : E) (y : F) (z : G) :
    TensorProduct.assocIsometry ℂ E F G ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) := by
  rw [TensorProduct.assocIsometry_apply, TensorProduct.assoc_tmul]

private def wireIndexEquiv (N : ℕ) (k : Fin (N + 1)) :
    (Fin (N + 1) → Fin 2) ≃ ({ j : Fin (N + 1) // j ≠ k } → Fin 2) × Fin 2 where
  toFun f := (fun j ↦ f j.1, f k)
  invFun p i := if hi : i = k then p.2 else p.1 ⟨i, hi⟩
  left_inv f := funext fun i ↦ by by_cases hi : i = k <;> simp [hi]
  right_inv p := Prod.ext (funext fun x ↦ by simp [x.2]) (by simp)

private noncomputable def wireRegEquiv (N : ℕ) (k : Fin (N + 1)) :
    EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ({ j : Fin (N + 1) // j ≠ k } → Fin 2) ⊗[ℂ]
        EuclideanSpace ℂ (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (wireIndexEquiv N k)).trans
    ((EuclideanSpace.basisFun ({ j : Fin (N + 1) // j ≠ k } → Fin 2) ℂ).tensorProduct
      (EuclideanSpace.basisFun (Fin 2) ℂ)).repr.symm

private noncomputable def wireSplitEquiv (N : ℕ) (k : Fin (N + 1)) (S : Type*)
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] :
    (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ({ j : Fin (N + 1) // j ≠ k } → Fin 2) ⊗[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
  (TensorProduct.congrIsometry (wireRegEquiv N k) (LinearIsometryEquiv.refl ℂ S)).trans
    (TensorProduct.assocIsometry ℂ _ (EuclideanSpace ℂ (Fin 2)) S)

private lemma wireSplitEquiv_single_tmul {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (N : ℕ) (k : Fin (N + 1)) (f : Fin (N + 1) → Fin 2) (s : S) :
    wireSplitEquiv N k S (EuclideanSpace.single f 1 ⊗ₜ[ℂ] s) =
      EuclideanSpace.single (fun j : { j : Fin (N + 1) // j ≠ k } ↦ f j.1) 1 ⊗ₜ[ℂ]
        (EuclideanSpace.single (f k) 1 ⊗ₜ[ℂ] s) := by
  have hreg : wireRegEquiv N k (EuclideanSpace.single f 1) =
      EuclideanSpace.single (fun j : { j : Fin (N + 1) // j ≠ k } ↦ f j.1) 1 ⊗ₜ[ℂ]
        EuclideanSpace.single (f k) 1 := by
    rw [wireRegEquiv, LinearIsometryEquiv.trans_apply, EuclideanSpace.piLpCongrLeft_single]
    erw [OrthonormalBasis.repr_symm_single]
    rw [OrthonormalBasis.tensorProduct_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_apply]; rfl
  rw [wireSplitEquiv, LinearIsometryEquiv.trans_apply, congrIsometry_tmul,
    LinearIsometryEquiv.coe_refl, id_eq, hreg, assocIsometry_tmul]

private lemma wireSplitEquiv_symm_single_tmul {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (N : ℕ) (k : Fin (N + 1)) (f : Fin (N + 1) → Fin 2) (b : Fin 2)
    (s : S) :
    (wireSplitEquiv N k S).symm
        (EuclideanSpace.single (fun j : { j : Fin (N + 1) // j ≠ k } ↦ f j.1) 1 ⊗ₜ[ℂ]
          (EuclideanSpace.single b 1 ⊗ₜ[ℂ] s)) =
      EuclideanSpace.single (Function.update f k b) 1 ⊗ₜ[ℂ] s := by
  apply (wireSplitEquiv N k S).injective
  rw [(wireSplitEquiv N k S).apply_symm_apply, wireSplitEquiv_single_tmul]
  have hf : (fun j : { j : Fin (N + 1) // j ≠ k } ↦ Function.update f k b j.1) =
      (fun j : { j : Fin (N + 1) // j ≠ k } ↦ f j.1) :=
    funext fun j ↦ Function.update_of_ne j.2 b f
  rw [hf, Function.update_self]

private def twoWireIndexEquiv (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k) :
    (Fin (N + 1) → Fin 2) ≃ ({ j : Fin (N + 1) // j ≠ c ∧ j ≠ k } → Fin 2) × (Fin 2 × Fin 2)
    where
  toFun f := (fun j ↦ f j.1, (f c, f k))
  invFun p i := if hic : i = c then p.2.1 else if hik : i = k then p.2.2 else p.1 ⟨i, hic, hik⟩
  left_inv f := funext fun i ↦ by
    by_cases hic : i = c; · simp [hic]
    · by_cases hik : i = k <;> simp [hic, hik, hck.symm]
  right_inv p := Prod.ext (funext fun x ↦ by simp [x.2.1, x.2.2])
    (Prod.ext (by simp) (by simp [hck.symm]))

private noncomputable def twoWireRegEquiv (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k) :
    EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ({ j : Fin (N + 1) // j ≠ c ∧ j ≠ k } → Fin 2) ⊗[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (twoWireIndexEquiv N c k hck)).trans
    ((EuclideanSpace.basisFun ({ j : Fin (N + 1) // j ≠ c ∧ j ≠ k } → Fin 2) ℂ).tensorProduct
      ((EuclideanSpace.basisFun (Fin 2) ℂ).tensorProduct
        (EuclideanSpace.basisFun (Fin 2) ℂ))).repr.symm

private noncomputable def twoWireSplitEquiv (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S] :
    (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ({ j : Fin (N + 1) // j ≠ c ∧ j ≠ k } → Fin 2) ⊗[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :=
  ((TensorProduct.congrIsometry (twoWireRegEquiv N c k hck) (LinearIsometryEquiv.refl ℂ S)).trans
    (TensorProduct.assocIsometry ℂ _ _ S)).trans (TensorProduct.congrIsometry
      (LinearIsometryEquiv.refl ℂ _) (TensorProduct.assocIsometry ℂ _ _ S))

private lemma twoWireSplitEquiv_single_tmul {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (f : Fin (N + 1) → Fin 2) (s : S) :
    twoWireSplitEquiv N c k hck S (EuclideanSpace.single f 1 ⊗ₜ[ℂ] s) =
      EuclideanSpace.single (fun j : { j : Fin (N + 1) // j ≠ c ∧ j ≠ k } ↦ f j.1) 1 ⊗ₜ[ℂ]
        (EuclideanSpace.single (f c) 1 ⊗ₜ[ℂ] (EuclideanSpace.single (f k) 1 ⊗ₜ[ℂ] s)) := by
  have hreg : twoWireRegEquiv N c k hck (EuclideanSpace.single f 1) =
      EuclideanSpace.single (fun j : { j : Fin (N + 1) // j ≠ c ∧ j ≠ k } ↦ f j.1) 1 ⊗ₜ[ℂ]
        (EuclideanSpace.single (f c) 1 ⊗ₜ[ℂ] EuclideanSpace.single (f k) 1) := by
    rw [twoWireRegEquiv, LinearIsometryEquiv.trans_apply, EuclideanSpace.piLpCongrLeft_single]
    erw [OrthonormalBasis.repr_symm_single]
    rw [OrthonormalBasis.tensorProduct_apply, OrthonormalBasis.tensorProduct_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
    rfl
  rw [twoWireSplitEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq, hreg, assocIsometry_tmul,
    congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq, assocIsometry_tmul]

private lemma twoWireSplitEquiv_symm_single_tmul {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (f : Fin (N + 1) → Fin 2) (b : Fin 2) (s : S) :
    (twoWireSplitEquiv N c k hck S).symm
        (EuclideanSpace.single (fun j : { j : Fin (N + 1) // j ≠ c ∧ j ≠ k } ↦ f j.1) 1 ⊗ₜ[ℂ]
          (EuclideanSpace.single (f c) 1 ⊗ₜ[ℂ] (EuclideanSpace.single b 1 ⊗ₜ[ℂ] s))) =
      EuclideanSpace.single (Function.update f k b) 1 ⊗ₜ[ℂ] s := by
  apply (twoWireSplitEquiv N c k hck S).injective
  rw [(twoWireSplitEquiv N c k hck S).apply_symm_apply, twoWireSplitEquiv_single_tmul]
  have hf : (fun j : { j : Fin (N + 1) // j ≠ c ∧ j ≠ k } ↦ Function.update f k b j.1) =
      (fun j : { j : Fin (N + 1) // j ≠ c ∧ j ≠ k } ↦ f j.1) :=
    funext fun j ↦ Function.update_of_ne j.2.2 b f
  rw [hf, Function.update_of_ne hck, Function.update_self]

private lemma zeroCtrlPerm_invol (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (f : Fin (N + 1) → Fin 2) :
    let g := fun f : Fin (N + 1) → Fin 2 ↦ Function.update f k (f k + if f c = 0 then 1 else 0)
    g (g f) = f := funext fun i ↦ by
  dsimp only; rw [Function.update_of_ne hck]
  by_cases hik : i = k
  · subst hik; simp only [Function.update_self]
    exact (by decide : ∀ a b : Fin 2, a + b + b = a) _ _
  · rw [Function.update_of_ne hik, Function.update_of_ne hik]

private def zeroCtrlPerm (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k) :
    (Fin (N + 1) → Fin 2) ≃ (Fin (N + 1) → Fin 2) where
  toFun f := Function.update f k (f k + if f c = 0 then (1 : Fin 2) else 0)
  invFun f := Function.update f k (f k + if f c = 0 then (1 : Fin 2) else 0)
  left_inv := zeroCtrlPerm_invol N c k hck
  right_inv := zeroCtrlPerm_invol N c k hck

end BasisAndSplits

section RecursiveStates

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

private lemma ket_tmul_decomposition (x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :
    x = ket0 ⊗ₜ[ℂ] braLeft (S := S) ket0 x + ket1 ⊗ₜ[ℂ] braLeft (S := S) ket1 x := by
  obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x; simp [braLeft_tmul]

/-- Recursive output-sector states `φ₁^{(n+1)}` produced by repeatedly looping the `|1⟩` branch
through `U` with `Ω = I`. -/
noncomputable def circuitPhi1
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
    ℕ → S → S
  | 0, ψ₀ => braLeft (S := S) ket1 (U (ket0 ⊗ₜ[ℂ] ψ₀))
  | n + 1, ψ₀ => braLeft (S := S) ket1 (U (ket1 ⊗ₜ[ℂ] circuitPhi1 U n ψ₀))

/-- Recursive output-sector states `φ₀^{(n+1)}` emitted into `|0⟩` at step `n` of the Figure 7
circuit (`Ω = I`). -/
noncomputable def circuitPhi0
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
    ℕ → S → S
  | 0, ψ₀ => braLeft (S := S) ket0 (U (ket0 ⊗ₜ[ℂ] ψ₀))
  | n + 1, ψ₀ => braLeft (S := S) ket0 (U (ket1 ⊗ₜ[ℂ] circuitPhi1 U n ψ₀))

@[simp] theorem circuitPhi1_zero
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) (ψ₀ : S) :
    circuitPhi1 U 0 ψ₀ = braLeft (S := S) ket1 (U (ket0 ⊗ₜ[ℂ] ψ₀)) := by rfl

@[simp] theorem circuitPhi1_succ
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (n : ℕ) (ψ₀ : S) :
    circuitPhi1 U (n + 1) ψ₀ = braLeft (S := S) ket1 (U (ket1 ⊗ₜ[ℂ] circuitPhi1 U n ψ₀)) := by
  rfl

@[simp] theorem circuitPhi0_zero
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) (ψ₀ : S) :
    circuitPhi0 U 0 ψ₀ = braLeft (S := S) ket0 (U (ket0 ⊗ₜ[ℂ] ψ₀)) := by rfl

@[simp] theorem circuitPhi0_succ
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (n : ℕ) (ψ₀ : S) :
    circuitPhi0 U (n + 1) ψ₀ = braLeft (S := S) ket0 (U (ket1 ⊗ₜ[ℂ] circuitPhi1 U n ψ₀)) := by
  rfl

/-- Initial pass splitting `U (|0⟩ ⊗ ψ₀) = |0⟩ ⊗ φ₀^{(1)} + |1⟩ ⊗ φ₁^{(1)}`. -/
theorem unitary_ket0_tmul_eq
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) (ψ₀ : S) :
    U (ket0 ⊗ₜ[ℂ] ψ₀) =
      ket0 ⊗ₜ[ℂ] circuitPhi0 U 0 ψ₀ + ket1 ⊗ₜ[ℂ] circuitPhi1 U 0 ψ₀ :=
  ket_tmul_decomposition (U (ket0 ⊗ₜ[ℂ] ψ₀))

/-- Inductive pass splitting `U (|1⟩ ⊗ φ₁^{(n+1)}) = |0⟩ ⊗ φ₀^{(n+2)} + |1⟩ ⊗ φ₁^{(n+2)}`. -/
theorem unitary_ket1_tmul_circuitPhi1
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (n : ℕ) (ψ₀ : S) :
    U (ket1 ⊗ₜ[ℂ] circuitPhi1 U n ψ₀) =
      ket0 ⊗ₜ[ℂ] circuitPhi0 U (n + 1) ψ₀ + ket1 ⊗ₜ[ℂ] circuitPhi1 U (n + 1) ψ₀ :=
  ket_tmul_decomposition (U (ket1 ⊗ₜ[ℂ] circuitPhi1 U n ψ₀))

section IterPhiCorrespondence

variable [FiniteDimensional ℂ S]

private lemma orthogonalProjectionOnto_orth_eq_controlZeroEquiv
    (x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :
    (controlOneSubspace S)ᗮ.orthogonalProjectionOnto x =
      controlZeroEquiv S (braLeft (S := S) ket0 x) := by
  obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x
  apply Subtype.ext
  rw [← (controlOneSubspace S)ᗮ.starProjection_apply, map_add,
    starProjection_controlOneSubspace_orth_ket0, starProjection_controlOneSubspace_orth_ket1,
    add_zero, coe_controlZeroEquiv]
  simp [braLeft_tmul]

private lemma orthogonalProjectionOnto_eq_controlOneEquiv
    (x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :
    (controlOneSubspace S).orthogonalProjectionOnto x =
      controlOneEquiv S (braLeft (S := S) ket1 x) := by
  obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x; simp [braLeft_tmul]

/-- Correspondence between `circuitPhi1 ((controlledGate Ω).trans U)` and `iterPhi1 U Ω_ctrl`. -/
theorem controlOneEquiv_circuitPhi1_controlledGate
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) (n : ℕ) (ψ₀ : S) :
    let Ω_ctrl : controlOneSubspace S ≃ₗᵢ[ℂ] controlOneSubspace S :=
      (controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S))
    controlOneEquiv S (circuitPhi1 ((controlledGate Ω).trans U) n ψ₀) =
      iterPhi1 U Ω_ctrl n (controlZeroEquiv S ψ₀) := by
  intro Ω_ctrl
  induction n with
  | zero =>
    rw [circuitPhi1_zero, iterPhi1_zero, block10_apply, LinearIsometryEquiv.trans_apply,
      controlledGate_apply_ket0, coe_controlZeroEquiv, orthogonalProjectionOnto_eq_controlOneEquiv]
  | succ n ih =>
    rw [circuitPhi1_succ, iterPhi1_succ, block11_apply, loopOp_apply,
      LinearIsometryEquiv.trans_apply, controlledGate_apply_ket1,
      orthogonalProjectionOnto_eq_controlOneEquiv]
    have hΩ : (Ω_ctrl (iterPhi1 U Ω_ctrl n (controlZeroEquiv S ψ₀)) :
        EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) =
        ket1 ⊗ₜ[ℂ] Ω (circuitPhi1 ((controlledGate Ω).trans U) n ψ₀) := by
      rw [← ih]; simp [Ω_ctrl]
    rw [hΩ]

/-- Correspondence between `circuitPhi0 ((controlledGate Ω).trans U)` and `iterPhi0 U Ω_ctrl`. -/
theorem controlZeroEquiv_circuitPhi0_controlledGate
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) (n : ℕ) (ψ₀ : S) :
    let Ω_ctrl : controlOneSubspace S ≃ₗᵢ[ℂ] controlOneSubspace S :=
      (controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S))
    controlZeroEquiv S (circuitPhi0 ((controlledGate Ω).trans U) n ψ₀) =
      iterPhi0 U Ω_ctrl n (controlZeroEquiv S ψ₀) := by
  intro Ω_ctrl
  cases n with
  | zero =>
    rw [circuitPhi0_zero, iterPhi0_zero, block00_apply, LinearIsometryEquiv.trans_apply,
      controlledGate_apply_ket0, coe_controlZeroEquiv,
      orthogonalProjectionOnto_orth_eq_controlZeroEquiv]
  | succ n =>
    rw [circuitPhi0_succ, iterPhi0_succ, block01_apply, LinearIsometryEquiv.trans_apply,
      controlledGate_apply_ket1, orthogonalProjectionOnto_orth_eq_controlZeroEquiv]
    have hΩ : (Ω_ctrl (iterPhi1 U Ω_ctrl n (controlZeroEquiv S ψ₀)) :
        EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) =
        ket1 ⊗ₜ[ℂ] Ω (circuitPhi1 ((controlledGate Ω).trans U) n ψ₀) := by
      rw [← controlOneEquiv_circuitPhi1_controlledGate U Ω n ψ₀]; simp [Ω_ctrl]
    rw [hΩ]

omit [FiniteDimensional ℂ S] in
private lemma controlledGate_refl_eq_refl :
    controlledGate (LinearIsometryEquiv.refl ℂ S) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) := by
  ext x; obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x; simp

omit [FiniteDimensional ℂ S] in
private lemma controlOneEquiv_refl_conj :
    (controlOneEquiv S).symm.trans ((LinearIsometryEquiv.refl ℂ S).trans (controlOneEquiv S)) =
      LinearIsometryEquiv.refl ℂ (controlOneSubspace S) := by ext1 x; simp

/-- Matching `circuitPhi1 U n ψ₀` with `iterPhi1 U refl n (controlZeroEquiv S ψ₀)`. -/
theorem controlOneEquiv_circuitPhi1
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (n : ℕ) (ψ₀ : S) :
    controlOneEquiv S (circuitPhi1 U n ψ₀) =
      iterPhi1 U (LinearIsometryEquiv.refl ℂ (controlOneSubspace S)) n
        (controlZeroEquiv S ψ₀) := by
  simpa [controlOneEquiv_refl_conj, controlledGate_refl_eq_refl] using
    controlOneEquiv_circuitPhi1_controlledGate U (LinearIsometryEquiv.refl ℂ S) n ψ₀

/-- Matching `circuitPhi0 U n ψ₀` with `iterPhi0 U refl n (controlZeroEquiv S ψ₀)`. -/
theorem controlZeroEquiv_circuitPhi0
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (n : ℕ) (ψ₀ : S) :
    controlZeroEquiv S (circuitPhi0 U n ψ₀) =
      iterPhi0 U (LinearIsometryEquiv.refl ℂ (controlOneSubspace S)) n
        (controlZeroEquiv S ψ₀) := by
  simpa [controlOneEquiv_refl_conj, controlledGate_refl_eq_refl] using
    controlZeroEquiv_circuitPhi0_controlledGate U (LinearIsometryEquiv.refl ℂ S) n ψ₀

end IterPhiCorrespondence

end RecursiveStates

section CircuitGates

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Unitary gate `U` acting on `(wire k, S)` inside `(ℂ²)^{⊗(N+1)} ⊗ S`. -/
noncomputable def applyWireU (N : ℕ) (k : Fin (N + 1))
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
    (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) :=
  (wireSplitEquiv N k S).trans ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ _)
    U).trans (wireSplitEquiv N k S).symm)

/-- Controlled unitary gate `C(U)` with `1`-control on wire `c` and target `(wire k, S)`. -/
noncomputable def controlledWireU (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
    (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) :=
  (twoWireSplitEquiv N c k hck S).trans ((TensorProduct.congrIsometry
    (LinearIsometryEquiv.refl ℂ _) (controlledGate U)).trans (twoWireSplitEquiv N c k hck S).symm)

/-- Zero-controlled `CNOT` gate flipping wire `k` when control wire `c` is in state `|0⟩`. -/
noncomputable def zeroControlledCNOT (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k) :
    (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) :=
  TensorProduct.congrIsometry (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (zeroCtrlPerm N c k hck))
    (LinearIsometryEquiv.refl ℂ S)

private noncomputable def fig7Step (N : ℕ)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (acc : (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S)) (k : Fin N) :
    (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) :=
  acc.trans ((controlledWireU N k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).ne U).trans
    (zeroControlledCNOT N k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).ne))

/-- Full Figure 7 multiqubit circuit of `N` controlled stages acting on `N + 1` control qubits
together with target sector `S`. -/
noncomputable def fig7Circuit (N : ℕ)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
    (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ⊗[ℂ] S) :=
  (List.finRange N).foldl (fig7Step N U) (applyWireU N 0 U)

private lemma applyWireU_single_tmul (N : ℕ) (k : Fin (N + 1))
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (f : Fin (N + 1) → Fin 2) (s s₀ s₁ : S)
    (hU : U (EuclideanSpace.single (f k) 1 ⊗ₜ[ℂ] s) = ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁) :
    applyWireU N k U (EuclideanSpace.single f 1 ⊗ₜ[ℂ] s) =
      EuclideanSpace.single (Function.update f k 0) 1 ⊗ₜ[ℂ] s₀ +
        EuclideanSpace.single (Function.update f k 1) 1 ⊗ₜ[ℂ] s₁ := by
  rw [applyWireU, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    wireSplitEquiv_single_tmul, congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq, hU,
    TensorProduct.tmul_add, map_add, ket0_def, ket1_def,
    wireSplitEquiv_symm_single_tmul, wireSplitEquiv_symm_single_tmul]

private lemma controlledWireU_single_tmul_zero (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (f : Fin (N + 1) → Fin 2) (hfc : f c = 0) (s : S) :
    controlledWireU N c k hck U (EuclideanSpace.single f 1 ⊗ₜ[ℂ] s) =
      EuclideanSpace.single f 1 ⊗ₜ[ℂ] s := by
  rw [controlledWireU, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    twoWireSplitEquiv_single_tmul, congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq]
  have hket : EuclideanSpace.single (f c) (1 : ℂ) = ket0 := by rw [hfc, ← ket0_def]
  rw [hket, controlledGate_apply_ket0, ← hket, ← twoWireSplitEquiv_single_tmul N c k hck f s,
    (twoWireSplitEquiv N c k hck S).symm_apply_apply]

private lemma controlledWireU_single_tmul_one (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (f : Fin (N + 1) → Fin 2) (hfc : f c = 1) (s s₀ s₁ : S)
    (hU : U (EuclideanSpace.single (f k) 1 ⊗ₜ[ℂ] s) = ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁) :
    controlledWireU N c k hck U (EuclideanSpace.single f 1 ⊗ₜ[ℂ] s) =
      EuclideanSpace.single (Function.update f k 0) 1 ⊗ₜ[ℂ] s₀ +
        EuclideanSpace.single (Function.update f k 1) 1 ⊗ₜ[ℂ] s₁ := by
  rw [controlledWireU, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    twoWireSplitEquiv_single_tmul, congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq]
  have hket : EuclideanSpace.single (f c) (1 : ℂ) = ket1 := by rw [hfc, ← ket1_def]
  rw [hket, controlledGate_apply_ket1, ← hket, hU, TensorProduct.tmul_add, TensorProduct.tmul_add,
    map_add, ket0_def, ket1_def,
    twoWireSplitEquiv_symm_single_tmul, twoWireSplitEquiv_symm_single_tmul]

private lemma zeroControlledCNOT_single_tmul_zero (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (f : Fin (N + 1) → Fin 2) (hfc : f c = 0) (s : S) :
    zeroControlledCNOT N c k hck (EuclideanSpace.single f 1 ⊗ₜ[ℂ] s) =
      EuclideanSpace.single (Function.update f k (f k + 1)) 1 ⊗ₜ[ℂ] s := by
  rw [zeroControlledCNOT, congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq,
    EuclideanSpace.piLpCongrLeft_single]
  simp [zeroCtrlPerm, hfc]

private lemma zeroControlledCNOT_single_tmul_one (N : ℕ) (c k : Fin (N + 1)) (hck : c ≠ k)
    (f : Fin (N + 1) → Fin 2) (hfc : f c = 1) (s : S) :
    zeroControlledCNOT N c k hck (EuclideanSpace.single f 1 ⊗ₜ[ℂ] s) =
      EuclideanSpace.single f 1 ⊗ₜ[ℂ] s := by
  rw [zeroControlledCNOT, congrIsometry_tmul, LinearIsometryEquiv.coe_refl, id_eq,
    EuclideanSpace.piLpCongrLeft_single]
  have hperm : zeroCtrlPerm N c k hck f = f := funext fun i ↦ by simp [zeroCtrlPerm, hfc]
  rw [hperm]

private def partialCtrlFun (N m n : ℕ) (i : Fin (N + 1)) : Fin 2 :=
  if n ≤ (i : ℕ) ∧ (i : ℕ) ≤ m then 0 else 1

private lemma fig7Circuit_prefix_apply (N : ℕ)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (ψ₀ : S) (m : ℕ) (hm : m ≤ N) :
    ((List.finRange N).take m).foldl (fig7Step N U) (applyWireU N 0 U) (initKet N ⊗ₜ[ℂ] ψ₀) =
      (∑ n ∈ Finset.range (m + 1),
        EuclideanSpace.single (partialCtrlFun N m n) (1 : ℂ) ⊗ₜ[ℂ] circuitPhi0 U n ψ₀) +
        fig7AllOnesKet N ⊗ₜ[ℂ] circuitPhi1 U m ψ₀ := by
  induction m with
  | zero =>
    rw [List.take_zero, List.foldl_nil, zero_add, Finset.range_one, Finset.sum_singleton]
    have hU : U (EuclideanSpace.single ((fun i : Fin (N + 1) ↦ if i = 0 then (0 : Fin 2) else 1)
        0) 1 ⊗ₜ[ℂ] ψ₀) = ket0 ⊗ₜ[ℂ] circuitPhi0 U 0 ψ₀ + ket1 ⊗ₜ[ℂ] circuitPhi1 U 0 ψ₀ := by
      simp only [↓reduceIte, ← ket0_def]; exact unitary_ket0_tmul_eq U ψ₀
    have h0 : Function.update (fun i : Fin (N + 1) ↦ if i = 0 then (0 : Fin 2) else 1) 0 0 =
        partialCtrlFun N 0 0 := by
      ext i; by_cases hi : i = 0
      · subst hi; simp [partialCtrlFun]
      · have hne : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne hi
        simp [hi, partialCtrlFun, Nat.le_zero.not.mpr hne]
    have h1 : Function.update (fun i : Fin (N + 1) ↦ if i = 0 then (0 : Fin 2) else 1) 0 1 =
        fun _ ↦ 1 := by ext i; by_cases hi : i = 0 <;> simp [hi]
    rw [initKet_def, applyWireU_single_tmul N 0 U _ ψ₀ _ _ hU, h0, h1, fig7AllOnesKet_def]
  | succ m ih =>
    have hm' : m < N := hm
    have hlen : m < (List.finRange N).length := by simpa using hm'
    have htake : (List.finRange N).take (m + 1) = (List.finRange N).take m ++ [⟨m, hm'⟩] := by
      rw [List.take_succ_eq_append_getElem hlen, List.getElem_finRange]; rfl
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, fig7Step,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, ih (Nat.le_of_lt hm'),
      map_add, map_add, map_sum, map_sum]
    set k0 : Fin N := ⟨m, hm'⟩
    have hck : k0.castSucc ≠ k0.succ := (Fin.castSucc_lt_succ (i := k0)).ne
    have hbranch (n : ℕ) (hn : n ∈ Finset.range (m + 1)) :
        zeroControlledCNOT N k0.castSucc k0.succ hck
          (controlledWireU N k0.castSucc k0.succ hck U
            (EuclideanSpace.single (partialCtrlFun N m n) 1 ⊗ₜ[ℂ] circuitPhi0 U n ψ₀)) =
          EuclideanSpace.single (partialCtrlFun N (m + 1) n) 1 ⊗ₜ[ℂ] circuitPhi0 U n ψ₀ := by
      have hn_le : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hc0 : partialCtrlFun N m n k0.castSucc = 0 := by simp [partialCtrlFun, k0, hn_le]
      have hk1 : partialCtrlFun N m n k0.succ = 1 := by simp [partialCtrlFun, k0]
      rw [controlledWireU_single_tmul_zero N k0.castSucc k0.succ hck U _ hc0,
        zeroControlledCNOT_single_tmul_zero N k0.castSucc k0.succ hck _ hc0, hk1]
      have hupd : Function.update (partialCtrlFun N m n) k0.succ ((1 : Fin 2) + 1) =
          partialCtrlFun N (m + 1) n := by
        ext i; by_cases hi : i = k0.succ
        · subst hi; simp [partialCtrlFun, k0, Nat.le_succ_of_le hn_le]
        · have hne : (i : ℕ) ≠ m + 1 := fun h ↦ hi (Fin.ext (by simp [k0, h]))
          rw [Function.update_of_ne hi]; simp only [partialCtrlFun]; split_ifs <;> omega
      rw [hupd]
    have htail :
        zeroControlledCNOT N k0.castSucc k0.succ hck
          (controlledWireU N k0.castSucc k0.succ hck U
            (fig7AllOnesKet N ⊗ₜ[ℂ] circuitPhi1 U m ψ₀)) =
          EuclideanSpace.single (partialCtrlFun N (m + 1) (m + 1)) 1 ⊗ₜ[ℂ]
              circuitPhi0 U (m + 1) ψ₀ +
            fig7AllOnesKet N ⊗ₜ[ℂ] circuitPhi1 U (m + 1) ψ₀ := by
      have hU1 : U (EuclideanSpace.single ((fun _ : Fin (N + 1) ↦ (1 : Fin 2)) k0.succ) 1 ⊗ₜ[ℂ]
            circuitPhi1 U m ψ₀) =
          ket0 ⊗ₜ[ℂ] circuitPhi0 U (m + 1) ψ₀ + ket1 ⊗ₜ[ℂ] circuitPhi1 U (m + 1) ψ₀ := by
        rw [← ket1_def]; exact unitary_ket1_tmul_circuitPhi1 U m ψ₀
      rw [fig7AllOnesKet_def, controlledWireU_single_tmul_one N k0.castSucc k0.succ hck U _ rfl
          _ _ _ hU1, map_add,
        zeroControlledCNOT_single_tmul_one _ _ _ _ _ (by rw [Function.update_of_ne hck]),
        zeroControlledCNOT_single_tmul_one _ _ _ _ _ (by rw [Function.update_of_ne hck])]
      have hupd0 : Function.update (fun _ : Fin (N + 1) ↦ (1 : Fin 2)) k0.succ 0 =
          partialCtrlFun N (m + 1) (m + 1) := by
        ext i; by_cases hi : i = k0.succ
        · subst hi; simp [partialCtrlFun, k0]
        · have hne : (i : ℕ) ≠ m + 1 := fun h ↦ hi (Fin.ext (by simp [k0, h]))
          rw [Function.update_of_ne hi]; simp only [partialCtrlFun]; split_ifs <;> omega
      have hupd1 : Function.update (fun _ : Fin (N + 1) ↦ (1 : Fin 2)) k0.succ 1 = fun _ ↦ 1 := by
        ext i; by_cases hi : i = k0.succ <;> simp [hi]
      rw [hupd0, hupd1]
    rw [Finset.sum_congr rfl hbranch, htail, ← add_assoc]
    exact congrArg (· + _) (Finset.sum_range_succ _ _).symm

/-- Explicit output formula for the Figure 7 multiqubit circuit (`paper.v2.tex` lines 2856-2858):
`fig7Circuit N U (initKet N ⊗ₜ ψ₀) = (∑ n, fig7CtrlKet N n ⊗ₜ circuitPhi0 U n ψ₀) +
fig7AllOnesKet N ⊗ₜ circuitPhi1 U N ψ₀`. -/
theorem fig7Circuit_apply (N : ℕ)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (ψ₀ : S) :
    fig7Circuit N U (initKet N ⊗ₜ[ℂ] ψ₀) =
      (∑ n : Fin (N + 1), fig7CtrlKet N n ⊗ₜ[ℂ] circuitPhi0 U n ψ₀) +
        fig7AllOnesKet N ⊗ₜ[ℂ] circuitPhi1 U N ψ₀ := by
  have h := fig7Circuit_prefix_apply N U ψ₀ N (le_refl N)
  rw [List.take_of_length_le (by simp)] at h; rw [fig7Circuit, h]; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun n ↦
    EuclideanSpace.single (partialCtrlFun N N n) 1 ⊗ₜ[ℂ] circuitPhi0 U n ψ₀)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfun : partialCtrlFun N N n =
      fun i : Fin (N + 1) ↦ if (i : ℕ) < n then (1 : Fin 2) else 0 := by
    ext i; have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
    simp only [partialCtrlFun, hi, and_true]; split_ifs with h1 h2 <;> omega
  rw [hfun, ← fig7CtrlKet_def]

/-- No unitary rotation on the multiqubit control register can collapse `{fig7CtrlKet N n}`
(`N ≥ 1`) to a single product ket `v₀`. -/
theorem fig7CtrlKet_not_unitary_collapse {N : ℕ} (hN : 1 ≤ N)
    (v₀ : EuclideanSpace ℂ (Fin (N + 1) → Fin 2)) :
    ¬ ∃ W : EuclideanSpace ℂ (Fin (N + 1) → Fin 2) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (N + 1) → Fin 2),
      ∀ n : Fin (N + 1), W (fig7CtrlKet N n) = v₀ := by
  have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.mpr (Nat.succ_le_succ hN)
  exact orthonormal_not_unitary_collapse (fig7CtrlKet N) (orthonormal_fig7CtrlKet N) v₀

/-- Partial tracing the multiqubit control register on the stopped Figure 7 branch produces the
incoherent mixture `∑ n, |φ₀^{(n+1)}⟩⟨φ₀^{(n+1)}|`. -/
theorem partialTraceLeft_fig7Ctrl_branch (N : ℕ)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (ψ₀ : S) :
    partialTraceLeft
        (InnerProductSpace.rankOne ℂ
          (∑ n : Fin (N + 1), fig7CtrlKet N n ⊗ₜ[ℂ] circuitPhi0 U n ψ₀)
          (∑ n : Fin (N + 1), fig7CtrlKet N n ⊗ₜ[ℂ] circuitPhi0 U n ψ₀)) =
      ∑ n : Fin (N + 1), InnerProductSpace.rankOne ℂ (circuitPhi0 U n ψ₀) (circuitPhi0 U n ψ₀) :=
  partialTraceLeft_rankOne_sum_tmul (fig7CtrlKet N) (orthonormal_fig7CtrlKet N) _

/-- Partial tracing the full Figure 7 circuit output state over the control register gives
`(∑ n, |φ₀^{(n+1)}⟩⟨φ₀^{(n+1)}|) + |φ₁^{(N+1)}⟩⟨φ₁^{(N+1)}|`. -/
theorem partialTraceLeft_fig7Circuit (N : ℕ)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (ψ₀ : S) :
    partialTraceLeft
        (InnerProductSpace.rankOne ℂ (fig7Circuit N U (initKet N ⊗ₜ[ℂ] ψ₀))
          (fig7Circuit N U (initKet N ⊗ₜ[ℂ] ψ₀))) =
      (∑ n : Fin (N + 1),
          InnerProductSpace.rankOne ℂ (circuitPhi0 U n ψ₀) (circuitPhi0 U n ψ₀)) +
        InnerProductSpace.rankOne ℂ (circuitPhi1 U N ψ₀) (circuitPhi1 U N ψ₀) := by
  let u : Fin (N + 2) → EuclideanSpace ℂ (Fin (N + 1) → Fin 2) :=
    Fin.snoc (fig7CtrlKet N) (fig7AllOnesKet N)
  let φ : Fin (N + 2) → S := Fin.snoc (fun n ↦ circuitPhi0 U n ψ₀) (circuitPhi1 U N ψ₀)
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro i j
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => simp [u, fig7AllOnesKet_def]
      | cast j =>
        simp [u, Fin.ne_of_gt j.castSucc_lt_last,
          inner_eq_zero_symm.mpr (inner_fig7CtrlKet_fig7AllOnesKet N j)]
    | cast i => induction j using Fin.lastCases with
      | last => simp [u, Fin.ne_of_lt i.castSucc_lt_last, inner_fig7CtrlKet_fig7AllOnesKet N i]
      | cast j =>
        have hij : i.castSucc = j.castSucc ↔ i = j := Fin.castSucc_inj
        simpa [u, hij] using (orthonormal_iff_ite.mp (orthonormal_fig7CtrlKet N)) i j
  have hsum : fig7Circuit N U (initKet N ⊗ₜ[ℂ] ψ₀) = ∑ i : Fin (N + 2), u i ⊗ₜ[ℂ] φ i := by
    rw [fig7Circuit_apply, Fin.sum_univ_castSucc (n := N + 1)]
    simp [u, φ]
  rw [hsum, partialTraceLeft_rankOne_sum_tmul u hu φ, Fin.sum_univ_castSucc (n := N + 1)]
  simp [φ]

/-- When `1 ≤ N` and the Figure 7 components `circuitPhi0 U n ψ₀` are nonzero and pairwise
orthogonal, the partial-traced mixture differs from the coherent superposition
`|∑ n, φ₀^{(n+1)}⟩⟨∑ n, φ₀^{(n+1)}|`. -/
theorem fig7Ctrl_incoherent_mixture_ne_coherent_sum {N : ℕ} (hN : 1 ≤ N)
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (ψ₀ : S)
    (hφ_orth : ∀ ⦃i j : Fin (N + 1)⦄, i ≠ j → ⟪circuitPhi0 U i ψ₀, circuitPhi0 U j ψ₀⟫_ℂ = 0)
    (hφ_ne : ∀ i : Fin (N + 1), circuitPhi0 U i ψ₀ ≠ 0) :
    partialTraceLeft
        (InnerProductSpace.rankOne ℂ
          (∑ n : Fin (N + 1), fig7CtrlKet N n ⊗ₜ[ℂ] circuitPhi0 U n ψ₀)
          (∑ n : Fin (N + 1), fig7CtrlKet N n ⊗ₜ[ℂ] circuitPhi0 U n ψ₀)) =
        ∑ n : Fin (N + 1),
          InnerProductSpace.rankOne ℂ (circuitPhi0 U n ψ₀) (circuitPhi0 U n ψ₀) ∧
      partialTraceLeft
        (InnerProductSpace.rankOne ℂ
          (∑ n : Fin (N + 1), fig7CtrlKet N n ⊗ₜ[ℂ] circuitPhi0 U n ψ₀)
          (∑ n : Fin (N + 1), fig7CtrlKet N n ⊗ₜ[ℂ] circuitPhi0 U n ψ₀)) ≠
        InnerProductSpace.rankOne ℂ
          (∑ n : Fin (N + 1), circuitPhi0 U n ψ₀)
          (∑ n : Fin (N + 1), circuitPhi0 U n ψ₀) :=
  incoherent_mixture_ne_coherent_sum (Nat.succ_le_succ hN) (fig7CtrlKet N)
    (orthonormal_fig7CtrlKet N) (fun n ↦ circuitPhi0 U n ψ₀) hφ_orth hφ_ne

end CircuitGates

section HadamardSwapExample

private lemma hadamard_col0 :
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 + ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

private lemma hadamard_col1 :
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 + ‖(-((1 / Real.sqrt 2 : ℝ) : ℂ))‖ ^ 2 = 1 := by
  rw [norm_neg]; exact hadamard_col0

private lemma hadamard_orth :
    star ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
      star ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-((1 / Real.sqrt 2 : ℝ) : ℂ)) = 0 := by ring

/-- Single-qubit Hadamard gate `(1/√2) [[1, 1], [1, -1]]` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hadamard : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  beamSplitterUnitary ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ)
    ((1 / Real.sqrt 2 : ℝ) : ℂ) (-((1 / Real.sqrt 2 : ℝ) : ℂ))
    hadamard_col0 hadamard_col1 hadamard_orth

@[simp] theorem hadamard_ket0 :
    hadamard ket0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket0 + ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket1 := by
  ext i; fin_cases i <;> simp [hadamard]

@[simp] theorem hadamard_ket1 :
    hadamard ket1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket0 - ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket1 := by
  ext i; fin_cases i <;> simp [hadamard, sub_eq_add_neg]

/-- Concrete `N = 1`, `S = ℂ²` Figure 7 example with `U = (hadamard ⊗ id) ∘ swap` and `ψ₀ = |0⟩`
witnessing orthogonal nonzero components `φ₀^{(1)} = (1/√2)|0⟩` and `φ₀^{(2)} = (1/2)|1⟩`, no
unitary collapse, and strict inequality between the partial-traced mixture and the coherent sum. -/
theorem fig7_hadamard_swap_example :
    let S := EuclideanSpace ℂ (Fin 2)
    let U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
      (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ (Fin 2)) S).trans
        (TensorProduct.congrIsometry hadamard (LinearIsometryEquiv.refl ℂ S))
    circuitPhi0 U 0 ket0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket0 ∧
    circuitPhi0 U 1 ket0 = ((1 / 2 : ℝ) : ℂ) • ket1 ∧
    fig7Circuit 1 U (initKet 1 ⊗ₜ[ℂ] ket0) =
      (fig7CtrlKet 1 0 ⊗ₜ[ℂ] circuitPhi0 U 0 ket0 +
        fig7CtrlKet 1 1 ⊗ₜ[ℂ] circuitPhi0 U 1 ket0) +
      fig7AllOnesKet 1 ⊗ₜ[ℂ] circuitPhi1 U 1 ket0 ∧
    (∀ v₀ : EuclideanSpace ℂ (Fin 2 → Fin 2),
      ¬ ∃ W : EuclideanSpace ℂ (Fin 2 → Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 → Fin 2),
        ∀ n : Fin 2, W (fig7CtrlKet 1 n) = v₀) ∧
    partialTraceLeft
        (InnerProductSpace.rankOne ℂ
          (∑ n : Fin 2, fig7CtrlKet 1 n ⊗ₜ[ℂ] circuitPhi0 U n ket0)
          (∑ n : Fin 2, fig7CtrlKet 1 n ⊗ₜ[ℂ] circuitPhi0 U n ket0)) =
      InnerProductSpace.rankOne ℂ (circuitPhi0 U 0 ket0) (circuitPhi0 U 0 ket0) +
        InnerProductSpace.rankOne ℂ (circuitPhi0 U 1 ket0) (circuitPhi0 U 1 ket0) ∧
    partialTraceLeft
        (InnerProductSpace.rankOne ℂ
          (∑ n : Fin 2, fig7CtrlKet 1 n ⊗ₜ[ℂ] circuitPhi0 U n ket0)
          (∑ n : Fin 2, fig7CtrlKet 1 n ⊗ₜ[ℂ] circuitPhi0 U n ket0)) ≠
      InnerProductSpace.rankOne ℂ
        (∑ n : Fin 2, circuitPhi0 U n ket0) (∑ n : Fin 2, circuitPhi0 U n ket0) := by
  intro S U
  have hU0 : U (ket0 ⊗ₜ[ℂ] ket0) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket0 ⊗ₜ[ℂ] ket0) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket1 ⊗ₜ[ℂ] ket0) := by
    rw [LinearIsometryEquiv.trans_apply, TensorProduct.commIsometry_apply,
      TensorProduct.comm_tmul, congrIsometry_tmul, hadamard_ket0,
      LinearIsometryEquiv.coe_refl, id_eq, TensorProduct.add_tmul,
      ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  have hphi0_0 : circuitPhi0 U 0 ket0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket0 := by
    rw [circuitPhi0_zero, hU0, map_add, map_smul, map_smul, braLeft_tmul, braLeft_tmul]; simp
  have hphi1_0 : circuitPhi1 U 0 ket0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket0 := by
    rw [circuitPhi1_zero, hU0, map_add, map_smul, map_smul, braLeft_tmul, braLeft_tmul]; simp
  have hU1 : U (ket1 ⊗ₜ[ℂ] circuitPhi1 U 0 ket0) =
      ((1 / 2 : ℝ) : ℂ) • (ket0 ⊗ₜ[ℂ] ket1) + ((1 / 2 : ℝ) : ℂ) • (ket1 ⊗ₜ[ℂ] ket1) := by
    rw [hphi1_0, TensorProduct.tmul_smul, map_smul, LinearIsometryEquiv.trans_apply,
      TensorProduct.commIsometry_apply, TensorProduct.comm_tmul, congrIsometry_tmul,
      hadamard_ket0, LinearIsometryEquiv.coe_refl, id_eq, TensorProduct.add_tmul,
      ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_add, smul_smul, smul_smul]
    have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hhalf]
  have hphi0_1 : circuitPhi0 U 1 ket0 = ((1 / 2 : ℝ) : ℂ) • ket1 := by
    rw [circuitPhi0_succ, hU1, map_add, map_smul, map_smul, braLeft_tmul, braLeft_tmul]; simp
  have hφ_orth : ∀ ⦃i j : Fin 2⦄, i ≠ j → ⟪circuitPhi0 U i ket0, circuitPhi0 U j ket0⟫_ℂ = 0 :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [hphi0_0, hphi0_1, inner_smul_left, inner_smul_right, inner_ket0_ket1]; simp
      · rw [hphi0_0, hphi0_1, inner_smul_left, inner_smul_right, inner_ket1_ket0]; simp
      · exact absurd rfl hij
  have hφ_ne : ∀ i : Fin 2, circuitPhi0 U i ket0 ≠ 0 := fun i ↦ by
    fin_cases i
    · rw [hphi0_0]; exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) fun h ↦ by
        have hn := congrArg norm h; rw [norm_ket0, norm_zero] at hn; norm_num at hn
    · rw [hphi0_1]; exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) fun h ↦ by
        have hn := congrArg norm h; rw [norm_ket1, norm_zero] at hn; norm_num at hn
  obtain ⟨htr, hne⟩ := fig7Ctrl_incoherent_mixture_ne_coherent_sum (le_refl 1) U ket0 hφ_orth hφ_ne
  have htr' := htr; conv_rhs at htr' => rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
  have hcirc := fig7Circuit_apply 1 U ket0
  conv_rhs at hcirc => rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
  exact ⟨hphi0_0, hphi0_1, hcirc, fun v₀ ↦ fig7CtrlKet_not_unitary_collapse (le_refl 1) v₀,
    htr', hne⟩

end HadamardSwapExample

end Fig7MultiqubitCircuit

section PauliZAndAmbientIteration

/-- Pauli-`Z` unitary on `EuclideanSpace ℂ (Fin 2)` mapping `|0⟩ ↦ |0⟩` and `|1⟩ ↦ -|1⟩`. -/
noncomputable def pauliZ : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖x 0‖ ^ 2 + ‖-x 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2; simp

@[simp] theorem pauliZ_apply_zero (x : EuclideanSpace ℂ (Fin 2)) : pauliZ x 0 = x 0 := by rfl
@[simp] theorem pauliZ_apply_one (x : EuclideanSpace ℂ (Fin 2)) : pauliZ x 1 = -x 1 := by rfl
@[simp] theorem pauliZ_ket0 : pauliZ ket0 = ket0 := by ext i; fin_cases i <;> simp
@[simp] theorem pauliZ_ket1 : pauliZ ket1 = -ket1 := by ext i; fin_cases i <;> simp

/-- Spectral decomposition of Pauli-`Z`: `(pauliZ : ℂ² →L[ℂ] ℂ²) = ketProj0 - ketProj1`. -/
theorem pauliZ_toContinuousLinearMap_eq :
    (pauliZ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      ketProj0 - ketProj1 := by ext x i; fin_cases i <;> simp

section ZMeasurementProtocol

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] [CompleteSpace (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)]

private lemma embedSub_controlZeroEquiv_rankOne (s : S) :
    embedSub (controlOneSubspace S)ᗮ
        (InnerProductSpace.rankOne ℂ (controlZeroEquiv S s) (controlZeroEquiv S s)) =
      InnerProductSpace.rankOne ℂ (ket0 ⊗ₜ[ℂ] s) (ket0 ⊗ₜ[ℂ] s) := by
  rw [← QuantumChannel.toCP_apply, embedSub_toCP, superop_rankOne]; simp

private lemma embedSub_controlOneEquiv_rankOne (s : S) :
    embedSub (controlOneSubspace S)
        (InnerProductSpace.rankOne ℂ (controlOneEquiv S s) (controlOneEquiv S s)) =
      InnerProductSpace.rankOne ℂ (ket1 ⊗ₜ[ℂ] s) (ket1 ⊗ₜ[ℂ] s) := by
  rw [← QuantumChannel.toCP_apply, embedSub_toCP, superop_rankOne]; simp

omit [FiniteDimensional ℂ S] [CompleteSpace (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)] in
private lemma rankOne_tmul_eq_mapL (a : EuclideanSpace ℂ (Fin 2)) (s : S) :
    InnerProductSpace.rankOne ℂ (a ⊗ₜ[ℂ] s) (a ⊗ₜ[ℂ] s) =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ a a) (InnerProductSpace.rankOne ℂ s s) := by
  apply ContinuousLinearMap.coe_inj.mp; apply TensorProduct.ext'; intro x y
  change InnerProductSpace.rankOne ℂ _ _ (x ⊗ₜ[ℂ] y) = TensorProduct.mapL _ _ (x ⊗ₜ[ℂ] y)
  simp only [InnerProductSpace.rankOne_apply, TensorProduct.mapL_tmul, TensorProduct.inner_tmul]
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]

omit [FiniteDimensional ℂ S] [CompleteSpace (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)] in
private lemma mapL_sum_right {ι : Type*} (s : Finset ι)
    (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (f : ι → S →L[ℂ] S) :
    TensorProduct.mapL P (∑ k ∈ s, f k) = ∑ k ∈ s, TensorProduct.mapL P (f k) := by
  apply ContinuousLinearMap.coe_inj.mp; apply TensorProduct.ext'; intro a y
  change TensorProduct.mapL P (∑ k ∈ s, f k) (a ⊗ₜ[ℂ] y) =
    (∑ k ∈ s, TensorProduct.mapL P (f k)) (a ⊗ₜ[ℂ] y)
  simp only [TensorProduct.mapL_tmul, sum_apply, TensorProduct.tmul_sum]

private lemma zMeasurement_iter0
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) (k : ℕ) (ψ₀ : S) :
    channelIter0 (controlOneSubspace S) (controlOneSubspace S)
        (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv
          ((controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S))))
        k (InnerProductSpace.rankOne ℂ (controlZeroEquiv S ψ₀) (controlZeroEquiv S ψ₀)) =
      InnerProductSpace.rankOne ℂ
        (controlZeroEquiv S (circuitPhi0 ((controlledGate Ω).trans U) k ψ₀))
        (controlZeroEquiv S (circuitPhi0 ((controlledGate Ω).trans U) k ψ₀)) := by
  rw [channelIter0_ofLinearIsometryEquiv_rankOne]
  exact congrArg (fun v ↦ InnerProductSpace.rankOne ℂ v v)
    (controlZeroEquiv_circuitPhi0_controlledGate U Ω k ψ₀).symm

private lemma zMeasurement_iter1
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) (n : ℕ) (ψ₀ : S) :
    channelIter1 (controlOneSubspace S) (controlOneSubspace S)
        (QuantumChannel.ofLinearIsometryEquiv U)
        (QuantumChannel.ofLinearIsometryEquiv
          ((controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S))))
        n (InnerProductSpace.rankOne ℂ (controlZeroEquiv S ψ₀) (controlZeroEquiv S ψ₀)) =
      InnerProductSpace.rankOne ℂ
        (controlOneEquiv S (circuitPhi1 ((controlledGate Ω).trans U) n ψ₀))
        (controlOneEquiv S (circuitPhi1 ((controlledGate Ω).trans U) n ψ₀)) := by
  rw [channelIter1_ofLinearIsometryEquiv_rankOne]
  exact congrArg (fun v ↦ InnerProductSpace.rankOne ℂ v v)
    (controlOneEquiv_circuitPhi1_controlledGate U Ω n ψ₀).symm

private lemma zMeasurement_pow_eq1
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) (n : ℕ) (ψ₀ : S) :
    let Ω_ctrl : controlOneSubspace S ≃ₗᵢ[ℂ] controlOneSubspace S :=
      (controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S))
    let T := QuantumChannel.ofLinearIsometryEquiv U
    let R := QuantumChannel.ofLinearIsometryEquiv Ω_ctrl
    let U_Ω := (controlledGate Ω).trans U
    let ρ₀ := InnerProductSpace.rankOne ℂ (controlZeroEquiv S ψ₀) (controlZeroEquiv S ψ₀)
    (channelAmbientStep (controlOneSubspace S) (controlOneSubspace S) T R ^ n)
        (decohereChannel (controlOneSubspace S) (controlOneSubspace S) T
          (embedSub (controlOneSubspace S)ᗮ ρ₀)) =
      (∑ k ∈ Finset.range (n + 1), embedSub (controlOneSubspace S)ᗮ
        (InnerProductSpace.rankOne ℂ (controlZeroEquiv S (circuitPhi0 U_Ω k ψ₀))
          (controlZeroEquiv S (circuitPhi0 U_Ω k ψ₀)))) +
        embedSub (controlOneSubspace S) (InnerProductSpace.rankOne ℂ
          (controlOneEquiv S (circuitPhi1 U_Ω n ψ₀))
          (controlOneEquiv S (circuitPhi1 U_Ω n ψ₀))) := by
  intro Ω_ctrl T R U_Ω ρ₀
  have hpow := channelAmbientStep_pow_apply (controlOneSubspace S) (controlOneSubspace S) T R n ρ₀
  exact hpow.trans (congrArg₂ HAdd.hAdd
    (Finset.sum_congr rfl fun k _ ↦ congrArg _ (zMeasurement_iter0 U Ω k ψ₀))
    (congrArg (embedSub (controlOneSubspace S)) (zMeasurement_iter1 U Ω n ψ₀)))

/-- Non-selective `Z`-measurement protocol (`paper.v2.tex` lines 2901-2910): the `n`-th iterate of
`channelAmbientStep` on `|0⟩⟨0| ⊗ |ψ₀⟩⟨ψ₀|` equals the `P₀`-projected mixture of
`circuitPhi0 ((controlledGate Ω).trans U) k ψ₀` (`k ≤ n`) plus the `P₁`-projected active branch
`circuitPhi1 ((controlledGate Ω).trans U) n ψ₀`. -/
theorem zMeasurement_channelAmbientStep_pow
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) (n : ℕ) (ψ₀ : S) :
    let Ω_ctrl : controlOneSubspace S ≃ₗᵢ[ℂ] controlOneSubspace S :=
      (controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S))
    let T := QuantumChannel.ofLinearIsometryEquiv U
    let R := QuantumChannel.ofLinearIsometryEquiv Ω_ctrl
    let U_Ω := (controlledGate Ω).trans U
    let ρ₀ := InnerProductSpace.rankOne ℂ (controlZeroEquiv S ψ₀) (controlZeroEquiv S ψ₀)
    (channelAmbientStep (controlOneSubspace S) (controlOneSubspace S) T R ^ n)
        (decohereChannel (controlOneSubspace S) (controlOneSubspace S) T
          (embedSub (controlOneSubspace S)ᗮ ρ₀)) =
      (∑ k ∈ Finset.range (n + 1),
        embedSub (controlOneSubspace S)ᗮ
          (InnerProductSpace.rankOne ℂ (controlZeroEquiv S (circuitPhi0 U_Ω k ψ₀))
            (controlZeroEquiv S (circuitPhi0 U_Ω k ψ₀)))) +
        embedSub (controlOneSubspace S)
          (InnerProductSpace.rankOne ℂ (controlOneEquiv S (circuitPhi1 U_Ω n ψ₀))
            (controlOneEquiv S (circuitPhi1 U_Ω n ψ₀))) ∧
    (channelAmbientStep (controlOneSubspace S) (controlOneSubspace S) T R ^ n)
        (decohereChannel (controlOneSubspace S) (controlOneSubspace S) T
          (embedSub (controlOneSubspace S)ᗮ ρ₀)) =
      (∑ k ∈ Finset.range (n + 1),
        superop (TensorProduct.mapL ketProj0 (ContinuousLinearMap.id ℂ S))
          (InnerProductSpace.rankOne ℂ (ket0 ⊗ₜ[ℂ] circuitPhi0 U_Ω k ψ₀)
            (ket0 ⊗ₜ[ℂ] circuitPhi0 U_Ω k ψ₀))) +
        superop (TensorProduct.mapL ketProj1 (ContinuousLinearMap.id ℂ S))
          (InnerProductSpace.rankOne ℂ (ket1 ⊗ₜ[ℂ] circuitPhi1 U_Ω n ψ₀)
            (ket1 ⊗ₜ[ℂ] circuitPhi1 U_Ω n ψ₀)) ∧
    (channelAmbientStep (controlOneSubspace S) (controlOneSubspace S) T R ^ n)
        (decohereChannel (controlOneSubspace S) (controlOneSubspace S) T
          (embedSub (controlOneSubspace S)ᗮ ρ₀)) =
      TensorProduct.mapL ketProj0
          (∑ k ∈ Finset.range (n + 1),
            InnerProductSpace.rankOne ℂ (circuitPhi0 U_Ω k ψ₀) (circuitPhi0 U_Ω k ψ₀)) +
        TensorProduct.mapL ketProj1
          (InnerProductSpace.rankOne ℂ (circuitPhi1 U_Ω n ψ₀) (circuitPhi1 U_Ω n ψ₀)) := by
  intro Ω_ctrl T R U_Ω ρ₀
  have h1 := zMeasurement_pow_eq1 U Ω n ψ₀
  refine ⟨h1, h1.trans (congrArg₂ HAdd.hAdd (Finset.sum_congr rfl fun k _ ↦ ?_) ?_),
    h1.trans (congrArg₂ HAdd.hAdd ((Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (mapL_sum_right _ _ _).symm) ?_)⟩
  · rw [embedSub_controlZeroEquiv_rankOne (circuitPhi0 U_Ω k ψ₀), superop_rankOne,
      TensorProduct.mapL_tmul, ketProj0_ket0, ContinuousLinearMap.id_apply]
  · rw [embedSub_controlOneEquiv_rankOne (circuitPhi1 U_Ω n ψ₀), superop_rankOne,
      TensorProduct.mapL_tmul, ketProj1_ket1, ContinuousLinearMap.id_apply]
  · rw [embedSub_controlZeroEquiv_rankOne (circuitPhi0 U_Ω k ψ₀), ketProj0_def]
    exact rankOne_tmul_eq_mapL ket0 _
  · rw [embedSub_controlOneEquiv_rankOne (circuitPhi1 U_Ω n ψ₀), ketProj1_def]
    exact rankOne_tmul_eq_mapL ket1 _

/-- Asymptotic convergence of the non-selective `Z`-measurement protocol to the Kraus channel
`embedSub (controlOneSubspace S)ᗮ (krausChannel U Ω_ctrl (|ψ₀⟩⟨ψ₀|))`. -/
theorem tendsto_zMeasurement_channelAmbientStep_pow
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) (ψ₀ : S) :
    let Ω_ctrl : controlOneSubspace S ≃ₗᵢ[ℂ] controlOneSubspace S :=
      (controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S))
    let T := QuantumChannel.ofLinearIsometryEquiv U
    let R := QuantumChannel.ofLinearIsometryEquiv Ω_ctrl
    let ρ₀ := InnerProductSpace.rankOne ℂ (controlZeroEquiv S ψ₀) (controlZeroEquiv S ψ₀)
    Tendsto
      (fun n : ℕ ↦
        (channelAmbientStep (controlOneSubspace S) (controlOneSubspace S) T R ^ n)
          (decohereChannel (controlOneSubspace S) (controlOneSubspace S) T
            (embedSub (controlOneSubspace S)ᗮ ρ₀)))
      atTop (𝓝 (embedSub (controlOneSubspace S)ᗮ (krausChannel U Ω_ctrl ρ₀))) := by
  intro Ω_ctrl T R ρ₀
  have ht := tendsto_channelAmbientStep_pow T R (unitaryChannelReduction_converges U Ω_ctrl) ρ₀
  rw [channelReduction_unitary_eq_krausChannel U Ω_ctrl] at ht; exact ht

end ZMeasurementProtocol

section Equation218a

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Equivalence between `T₀₀ + T₁₀` and `T' ∘ H₀` (`decohereChannel` on `embedSub H₁ᗮ ρ₀`). -/
theorem channelBlock00_add_block10_eq_decohere (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelBlock00_add_block10 H₁ F₁ T ρ₀ = decohereChannel H₁ F₁ T (embedSub H₁ᗮ ρ₀) := by
  rw [channelBlock00_add_block10_apply, channelBlock00_apply, channelBlock10_apply,
    ← blockDecohereCP_eq_embedSub_projSub, decohereChannel_apply,
    blockDecohereCP_embedSub_orthogonal]

/-- Block form of the ambient iteration step `T̃ = F₀ + T̃₀₁ + T̃₁₁` (`(5.2)`/`eq:2.18a`). -/
theorem channelAmbientStep_eq_block (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (ρ : F →L[ℂ] F) :
    channelAmbientStep H₁ F₁ T R ρ =
      embedSub F₁ᗮ (projSub F₁ᗮ ρ) + embedSub F₁ᗮ (channelLoop01 H₁ F₁ T R (projSub F₁ ρ)) +
        embedSub F₁ (channelLoop11 H₁ F₁ T R (projSub F₁ ρ)) := by
  rw [channelAmbientStep_apply, decohereChannel_apply, blockDecohereCP_embedSub,
    blockDecohereCP_eq_embedSub_projSub, channelLoop01_apply, channelLoop11_apply, add_assoc]

/-- Superoperator-projector form of `channelAmbientStep`:
`T̃ ρ = superop F₀ ρ + embedSub F₀ (T̃₀₁ (F₁ ρ)) + embedSub F₁ (T̃₁₁ (F₁ ρ))`. -/
theorem channelAmbientStep_eq_superop_add_loop (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (ρ : F →L[ℂ] F) :
    channelAmbientStep H₁ F₁ T R ρ =
      superop F₁ᗮ.starProjection ρ + embedSub F₁ᗮ (channelLoop01 H₁ F₁ T R (projSub F₁ ρ)) +
        embedSub F₁ (channelLoop11 H₁ F₁ T R (projSub F₁ ρ)) := by
  rw [channelAmbientStep_eq_block, embedSub_projSub, superop_apply,
    F₁ᗮ.starProjection_isSymmetric.clm_adjoint_eq]

/-- Equation `(5.2)` (`eq:2.18a`, `paper.v2.tex` lines 2916-2923):
`T̃^n ((T₀₀ + T₁₀) ρ₀) → embedSub F₁ᗮ ((R · T) ρ₀)` as `n → ∞`. -/
theorem tendsto_channelAmbientStep_pow_block00_add_block10 (H₁ : Submodule ℂ H)
    (F₁ : Submodule ℂ F) (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁)
    (hconv : ChannelConverges H₁ F₁ T R) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    Tendsto
      (fun n : ℕ ↦ (channelAmbientStep H₁ F₁ T R ^ n) (channelBlock00_add_block10 H₁ F₁ T ρ₀))
      atTop (𝓝 (embedSub F₁ᗮ (channelReduction T R hconv ρ₀))) := by
  simp_rw [channelBlock00_add_block10_eq_decohere]
  exact tendsto_channelAmbientStep_pow T R hconv ρ₀

end Equation218a

end PauliZAndAmbientIteration

end Papers.arxiv_2407_19536
