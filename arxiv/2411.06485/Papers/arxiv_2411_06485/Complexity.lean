module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Dubus, Joseph Cunningham, Jérémie
   Roland, "New random compiler for Hamiltonians via Markov Chains", arXiv:2411.06485,
   https://arxiv.org/abs/2411.06485. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06485.CompilerChannel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gate complexity bounds, Theorems 1–2, Corollary, and non-vacuity witnesses

Section 5 (`Sec:Complexity`, `main.tex:394-508`) and Section 1.2 (`main.tex:161-172`) of
Dubus–Cunningham–Roland (`arXiv:2411.06485`, `main.tex`),
establishing:

* `isDensityMatrix_pureState_of_norm`, `pureStateFidelity_error_lt_of_inducedNorm_lt`, and
  `rootFidelity_error_lt_of_inducedNorm_lt`: Fuchs–van de Graaf bridges from induced Schatten
  `1 → 1` channel error `< 2 ε₀` to strict `< ε₀` pure-state and Uhlmann root-fidelity error.
* Section 5.1 (Perfect gates): `expectedJumpGateCount` (Eq. (27)), `expectedSegmentGateCount`
  (accounting for the initial Algorithm 1 segment at `t = 0`), **Theorem 1**
  (`theorem_1_perfect_gates`), and a compiling counterexample
  (`theorem_1_initial_segment_counterexample`) showing the `+ α` initial-segment term is necessary
  in the small-`C T` regime.
* Renormalization (`renormNormSum`, `renormWeights`, `renormHams`), **Corollary**
  (`corollary_unweighted_sum`), and Table 1 / Informal Theorem scalings
  (`informal_theorem_table1_scalings`).
* Section 5.2 (Imperfect gates): `imperfectJumpGateCount` (Eq. (32)), `imperfectSegmentGateCount`,
  Eq. (34) (`imperfect_error_constraint_iff`), **Theorem 2** (`theorem_2_imperfect_gates`),
  the paper's exact Eq. (35) `λ` choice (`paperLambda`, `theorem_2_paper_lambda`), and a compiling
  small-regime counterexample (`eq35_small_regime_counterexample`).
* Concrete non-commuting 1-qubit Pauli-`X` / Pauli-`Z` joint non-vacuity witnesses
  (`pauliXZ_joint_nonvacuity_witness`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory Set Filter
open scoped ENNReal Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_06485

/-! ### Fuchs–van de Graaf fidelity bridges -/

section FidelityBridges

/-- Any unit vector `ψ` defines a pure density matrix `pureState ψ`. -/
theorem isDensityMatrix_pureState_of_norm {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (pureState ψ) :=
  ⟨posSemidef_pureState ψ, by rw [trace_pureState, hψ]; simp⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Pure-state fidelity bridge** (`main.tex:404-408`): if `‖E_T - Φ‖_{1 → 1} < 2 ε₀` and `Φ`
preserves density matrices, then for every unit vector `ψ`,
`1 - F(|U(T)ψ⟩⟨U(T)ψ|, Φ(|ψ⟩⟨ψ|)) < ε₀`. -/
theorem pureStateFidelity_error_lt_of_inducedNorm_lt
    {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (hHerm : ∀ s, (H s).IsHermitian)
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {T ε₀ : ℝ}
    (hΦ_dm : ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (Φ ρ))
    (hnorm : inducedSchattenNorm 1 (exactChannel H T - Φ) < 2 * ε₀)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    1 - pureStateFidelity (WithLp.toLp 2 (unitaryPropagator H T *ᵥ ψ.ofLp)) (Φ (pureState ψ)) <
      ε₀ := by
  have hψ_dm : IsDensityMatrix (pureState ψ) := isDensityMatrix_pureState_of_norm hψ
  have hUψ : ‖WithLp.toLp 2 (unitaryPropagator H T *ᵥ ψ.ofLp)‖ = 1 :=
    norm_unitaryPropagator_mulVec hH hHerm T hψ
  have hfvdg := one_sub_pureStateFidelity_le_half_schattenNorm_one hUψ (hΦ_dm _ hψ_dm)
  have heq : pureState (WithLp.toLp 2 (unitaryPropagator H T *ᵥ ψ.ofLp)) - Φ (pureState ψ) =
      (exactChannel H T - Φ) (pureState ψ) := by
    rw [LinearMap.sub_apply, exactChannel_pureState]
  have happly := schattenNorm_apply_le_inducedSchattenNorm 1 (exactChannel H T - Φ) (pureState ψ)
  rw [schattenNorm_one_of_isDensityMatrix hψ_dm, mul_one] at happly
  rw [heq] at hfvdg
  linarith

/-- **General Uhlmann root-fidelity bridge**: if `‖E_T - Φ‖_{1 → 1} < 2 ε₀` and `Φ` preserves
density matrices, then for every density matrix `σ`, `1 - rootFidelity (E_T σ) (Φ σ) < ε₀`. -/
theorem rootFidelity_error_lt_of_inducedNorm_lt
    {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (hHerm : ∀ s, (H s).IsHermitian)
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {T ε₀ : ℝ}
    (hΦ_dm : ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (Φ ρ))
    (hnorm : inducedSchattenNorm 1 (exactChannel H T - Φ) < 2 * ε₀)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    1 - rootFidelity (exactChannel H T σ) (Φ σ) < ε₀ := by
  have hfvdg := one_sub_rootFidelity_le_half_schattenNorm_one
    (isDensityMatrix_exactChannel hH hHerm T hσ) (hΦ_dm σ hσ)
  have happly := schattenNorm_apply_le_inducedSchattenNorm 1 (exactChannel H T - Φ) σ
  rw [schattenNorm_one_of_isDensityMatrix hσ, mul_one] at happly
  rw [LinearMap.sub_apply] at happly
  linarith

end FidelityBridges

/-! ### Section 5.1: Perfect Gates, Theorem 1, Renormalization, and Corollary -/

section PerfectGates

variable {κ : Type*} [Fintype κ]

/-- Expected gate count over CTMC transitions in Eq. (27) (`main.tex:401`):
`Ḡ_jumps = ∑_i w_i (α (λ - a_i) + β C) T`, where `λ = ∑_k a_k`. -/
def expectedJumpGateCount (w a : κ → ℝ) (α β C T : ℝ) : ℝ :=
  ∑ i : κ, w i * (α * (∑ k : κ, a k - a i) + β * C) * T

/-- Expected total segment gate count of Algorithm 1 on `[0, T]` (`T > 0`), including the initial
segment sampled at `t = 0`: `Ḡ_seg = α + ∑_i w_i (α (λ - a_i) + β C) T`. -/
def expectedSegmentGateCount (w a : κ → ℝ) (α β C T : ℝ) : ℝ :=
  α + expectedJumpGateCount w a α β C T

/-- Exact algebraic identity for `expectedJumpGateCount` in the balanced scheme `a_k = λ w_k`. -/
theorem expectedJumpGateCount_balanced_eq {w : κ → ℝ} (hw_sum : ∑ k : κ, w k = 1)
    (lam α β C T : ℝ) :
    expectedJumpGateCount w (fun k ↦ lam * w k) α β C T =
      T * (α * lam + β * C) - α * lam * T * ∑ i : κ, w i ^ 2 := by
  unfold expectedJumpGateCount
  have hsum_a : ∑ k : κ, lam * w k = lam := by rw [← Finset.mul_sum, hw_sum, mul_one]
  simp_rw [hsum_a]
  have hrew : ∀ i : κ, w i * (α * (lam - lam * w i) + β * C) * T =
      w i * (T * (α * lam + β * C)) - (α * lam * T) * w i ^ 2 := fun i ↦ by ring
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, ← Finset.mul_sum]

/-- **Eq. (27) upper bound** (`main.tex:401`): for `a_k = λ w_k` with `∑ w_k = 1`, `α, λ, T ≥ 0`,
`Ḡ_jumps ≤ T (α λ + β C)`. -/
theorem expectedJumpGateCount_balanced_le {w : κ → ℝ} (hw_sum : ∑ k : κ, w k = 1)
    {lam α β C T : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) (hT : 0 ≤ T) :
    expectedJumpGateCount w (fun k ↦ lam * w k) α β C T ≤ T * (α * lam + β * C) := by
  rw [expectedJumpGateCount_balanced_eq hw_sum]
  have hsq : 0 ≤ ∑ i : κ, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)
  have hnonneg : 0 ≤ α * lam * T * ∑ i : κ, w i ^ 2 := by positivity
  linarith

/-- Sharp upper bound for the full Algorithm 1 segment gate count including the initial segment:
`Ḡ_seg ≤ α + T (α λ + β C)`. -/
theorem expectedSegmentGateCount_balanced_le {w : κ → ℝ} (hw_sum : ∑ k : κ, w k = 1)
    {lam α β C T : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) (hT : 0 ≤ T) :
    expectedSegmentGateCount w (fun k ↦ lam * w k) α β C T ≤ α + T * (α * lam + β * C) := by
  unfold expectedSegmentGateCount
  linarith [expectedJumpGateCount_balanced_le hw_sum hlam hα hT (β := β) (C := C)]

/-- Whenever `1 ≤ λ T ∑ w_i²`, the self-transition discount absorbs the initial `+ α` segment
cost so `Ḡ_seg ≤ T (α λ + β C)` holds literally. -/
theorem expectedSegmentGateCount_balanced_le_of_selfTrans {w : κ → ℝ} (hw_sum : ∑ k : κ, w k = 1)
    {lam α β C T : ℝ} (hα : 0 ≤ α) (hself : 1 ≤ lam * T * ∑ i : κ, w i ^ 2) :
    expectedSegmentGateCount w (fun k ↦ lam * w k) α β C T ≤ T * (α * lam + β * C) := by
  unfold expectedSegmentGateCount
  rw [expectedJumpGateCount_balanced_eq hw_sum]
  have h1 : α ≤ α * (lam * T * ∑ i : κ, w i ^ 2) := by
    calc α = α * 1 := (mul_one α).symm
      _ ≤ α * (lam * T * ∑ i : κ, w i ^ 2) := mul_le_mul_of_nonneg_left hself hα
  linarith

/-- **Counterexample for the initial-segment `+ α` omission in Eq. (27) / Theorem 1**
(`main.tex:399-417`): on a 2-node uniform chain (`w = (1/2, 1/2)`) with `C = 1/10, T = 1, ε₀ = 1,
α = 1, β = 0`, EVERY rate `λ ≥ 0` has full segment gate count `Ḡ_seg ≥ 1 > 6/25`, strictly
exceeding `4 α C² T² / ε₀ + (2 α + β) C T = 6/25` (with exact value `28/25` at
`λ = 4 C² T / ε₀ + 2 C = 6/25`). -/
theorem theorem_1_initial_segment_counterexample :
    let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let C : ℝ := 1 / 10
    let T : ℝ := 1
    let ε₀ : ℝ := 1
    let α : ℝ := 1
    let β : ℝ := 0
    (∀ k, 0 ≤ w k) ∧ (∑ k : Fin 2, w k = 1) ∧ 0 < C ∧ 0 < T ∧ 0 < ε₀ ∧ 0 ≤ α ∧ 0 ≤ β ∧
      (∀ lam : ℝ, 0 ≤ lam →
        4 * α * C ^ 2 * T ^ 2 / ε₀ + (2 * α + β) * C * T <
          expectedSegmentGateCount w (fun k ↦ lam * w k) α β C T) ∧
      expectedSegmentGateCount w (fun k ↦ (4 * C ^ 2 * T / ε₀ + 2 * C) * w k) α β C T =
        28 / 25 := by
  dsimp only
  have hw_sum : ∑ _k : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
  refine ⟨fun _ ↦ by norm_num, hw_sum, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · intro lam hlam
    unfold expectedSegmentGateCount
    rw [expectedJumpGateCount_balanced_eq hw_sum]
    have hsq : ∑ _i : Fin 2, (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num [Fin.sum_univ_two]
    rw [hsq]
    linarith
  · unfold expectedSegmentGateCount
    rw [expectedJumpGateCount_balanced_eq hw_sum]
    have hsq : ∑ _i : Fin 2, (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num [Fin.sum_univ_two]
    rw [hsq]
    norm_num

end PerfectGates

section Renormalization

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Total spectral-norm weight `c = ∑_k ‖H_k‖_∞` used for renormalization of unweighted sums
`H = ∑_k H_k` (`main.tex:420-440`). -/
noncomputable def renormNormSum (H : κ → Matrix ι ι ℂ) : ℝ :=
  ∑ j : κ, ‖H j‖

/-- Renormalized probability weights `w_k = ‖H_k‖_∞ / ∑_j ‖H_j‖_∞` (`main.tex:425`). -/
noncomputable def renormWeights (H : κ → Matrix ι ι ℂ) (k : κ) : ℝ :=
  ‖H k‖ / renormNormSum H

/-- Renormalized Hamiltonians `H̃_k = (c / ‖H_k‖_∞) H_k` (with zero-safe guard when `H_k = 0`)
(`main.tex:426`). -/
noncomputable def renormHams (H : κ → Matrix ι ι ℂ) (k : κ) : Matrix ι ι ℂ :=
  if ‖H k‖ = 0 then 0 else ((renormNormSum H / ‖H k‖ : ℝ) : ℂ) • H k

/-- `renormNormSum H` is nonnegative. -/
theorem renormNormSum_nonneg (H : κ → Matrix ι ι ℂ) : 0 ≤ renormNormSum H :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `renormWeights H k` is nonnegative for all `k`. -/
theorem renormWeights_nonneg (H : κ → Matrix ι ι ℂ) (k : κ) : 0 ≤ renormWeights H k :=
  div_nonneg (norm_nonneg _) (renormNormSum_nonneg H)

/-- `renormWeights H` sums to `1` whenever `0 < renormNormSum H`. -/
theorem renormWeights_sum_eq_one {H : κ → Matrix ι ι ℂ} (hc : 0 < renormNormSum H) :
    ∑ k : κ, renormWeights H k = 1 := by
  unfold renormWeights
  rw [← Finset.sum_div]
  exact div_self hc.ne'

/-- `renormHams H k` is Hermitian whenever `H k` is Hermitian. -/
theorem isHermitian_renormHams {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian) (k : κ) :
    (renormHams H k).IsHermitian := by
  unfold renormHams
  split_ifs
  · exact Matrix.isHermitian_zero
  · rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hHerm k).eq]

/-- Every renormalized Hamiltonian has operator norm at most `c = ∑_j ‖H_j‖_∞`. -/
theorem norm_renormHams_le (H : κ → Matrix ι ι ℂ) (k : κ) :
    ‖renormHams H k‖ ≤ renormNormSum H := by
  unfold renormHams
  split_ifs with h0
  · simp [renormNormSum_nonneg H]
  · rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (renormNormSum_nonneg H) (norm_nonneg _)),
      div_mul_cancel₀ _ h0]

/-- Every nonzero renormalized Hamiltonian has operator norm equal to `c = ∑_j ‖H_j‖_∞`
(`main.tex:427`). -/
theorem norm_renormHams_eq_of_ne_zero {H : κ → Matrix ι ι ℂ} {k : κ} (hk : H k ≠ 0) :
    ‖renormHams H k‖ = renormNormSum H := by
  have h0 : ‖H k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  unfold renormHams
  simp only [h0, ↓reduceIte]
  rw [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (renormNormSum_nonneg H) (norm_nonneg _)),
    div_mul_cancel₀ _ h0]

/-- Renormalization reproduces the unweighted target sum `∑_k w_k H̃_k = ∑_k H_k`
(`main.tex:423`). -/
theorem targetHam_renorm_eq_sum {H : κ → Matrix ι ι ℂ} (hc : 0 < renormNormSum H) :
    targetHam (renormWeights H) (renormHams H) = ∑ k : κ, H k := by
  rw [targetHam_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold renormWeights renormHams
  split_ifs with h0
  · rw [smul_zero]
    exact (norm_eq_zero.mp h0).symm
  · rw [smul_smul, ← Complex.ofReal_mul]
    have hmul : ‖H k‖ / renormNormSum H * (renormNormSum H / ‖H k‖) = 1 := by
      field_simp [hc.ne', h0]
    rw [hmul, Complex.ofReal_one, one_smul]

/-- **Table 1 scaling specializations** (`main.tex:444-467`):
if `∀ k, ‖H_k‖_∞ ≤ C` then `c ≤ Q C` giving `O(Q² C² T² / ε₀)` gates; if `c ≤ √Q C` then the
bound sharpens to `O(Q C² T² / ε₀)` gates. -/
theorem informal_theorem_table1_scalings
    {H : κ → Matrix ι ι ℂ} {C T ε₀ α β : ℝ}
    (hε₀ : 0 < ε₀) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let Q : ℝ := Fintype.card κ
    let c := renormNormSum H
    ((∀ k, ‖H k‖ ≤ C) →
      (6 * α + β) * (c ^ 2 * T ^ 2 / ε₀) ≤ (6 * α + β) * (Q ^ 2 * C ^ 2 * T ^ 2 / ε₀)) ∧
    (c ≤ Real.sqrt Q * C →
      (6 * α + β) * (c ^ 2 * T ^ 2 / ε₀) ≤ (6 * α + β) * (Q * C ^ 2 * T ^ 2 / ε₀)) := by
  intro Q c
  have hc_nn : 0 ≤ c := renormNormSum_nonneg H
  have hQ_nn : 0 ≤ Q := Nat.cast_nonneg _
  constructor
  · intro hH_le
    have hc_le : c ≤ Q * C := by
      calc c = ∑ k : κ, ‖H k‖ := rfl
        _ ≤ ∑ _k : κ, C := Finset.sum_le_sum fun k _ ↦ hH_le k
        _ = Q * C := by simp [Q]
    have hsq : c ^ 2 ≤ (Q * C) ^ 2 := sq_le_sq' (by linarith) hc_le
    have hnum : c ^ 2 * T ^ 2 / ε₀ ≤ Q ^ 2 * C ^ 2 * T ^ 2 / ε₀ := by
      refine div_le_div_of_nonneg_right ?_ hε₀.le
      calc c ^ 2 * T ^ 2 ≤ (Q * C) ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg T)
        _ = Q ^ 2 * C ^ 2 * T ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left hnum (by linarith)
  · intro hc_sqrt
    have hsq : c ^ 2 ≤ (Real.sqrt Q * C) ^ 2 := sq_le_sq' (by linarith) hc_sqrt
    have hsqrt_sq : (Real.sqrt Q * C) ^ 2 = Q * C ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ_nn]
    rw [hsqrt_sq] at hsq
    have hnum : c ^ 2 * T ^ 2 / ε₀ ≤ Q * C ^ 2 * T ^ 2 / ε₀ := by
      refine div_le_div_of_nonneg_right ?_ hε₀.le
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg T)
    exact mul_le_mul_of_nonneg_left hnum (by linarith)

end Renormalization

section Theorem1AndCorollary

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Theorem 1 (Perfect gates)** (`main.tex:413-417`):
for any Hermitian `H_k` (`‖H_k‖_∞ ≤ C`, `0 < C`), probability weights `w` (`0 ≤ w_k, ∑ w_k = 1`),
`T > 0`, `ε₀ > 0`, and gate-cost parameters `α ≥ 0, β : ℝ`, choosing `λ = 4 C² T / ε₀ + 2 C`
ensures that Algorithm 1 (identically equal to the Lindblad channel `S_T`) preserves density
matrices, simulates `H = ∑_k w_k H_k` for duration `T` with strict trace-norm error `< 2 ε₀` and
strict pure-state and Uhlmann root-fidelity error `< ε₀`, and achieves:
* literal Eq. (27)/(29) jump gate bound `Ḡ_jumps ≤ 4 α C² T² / ε₀ + (2 α + β) C T`,
* sharp Algorithm 1 full-segment bound `Ḡ_seg ≤ α + 4 α C² T² / ε₀ + (2 α + β) C T`. -/
theorem theorem_1_perfect_gates
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {C T ε₀ α β : ℝ} (hC : 0 < C) (hH_le : ∀ k, ‖H k‖ ≤ C)
    (hT : 0 < T) (hε₀ : 0 < ε₀) (hα : 0 ≤ α) :
    ∃ lam : ℝ, 0 ≤ lam ∧ 2 * C < lam ∧
      let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
      let S_T := simChannel (fun _ ↦ H) A w continuous_const continuous_const T
      let E_T := exactChannel (fun _ ↦ targetHam w H) T
      (∀ σ, compilerChannelApply (exactSegChannel H) w lam T σ = S_T σ) ∧
      (∀ σ, IsDensityMatrix σ → IsDensityMatrix (S_T σ)) ∧
      inducedSchattenNorm 1 (E_T - S_T) < 2 * ε₀ ∧
      (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
        1 - pureStateFidelity
          (WithLp.toLp 2 (unitaryPropagator (fun _ ↦ targetHam w H) T *ᵥ ψ.ofLp))
          (S_T (pureState ψ)) < ε₀) ∧
      (∀ σ : Matrix ι ι ℂ, IsDensityMatrix σ →
        1 - rootFidelity (E_T σ) (S_T σ) < ε₀) ∧
      expectedJumpGateCount w (fun k ↦ lam * w k) α β C T ≤
        4 * α * C ^ 2 * T ^ 2 / ε₀ + (2 * α + β) * C * T ∧
      expectedSegmentGateCount w (fun k ↦ lam * w k) α β C T ≤
        α + 4 * α * C ^ 2 * T ^ 2 / ε₀ + (2 * α + β) * C * T := by
  let lam : ℝ := 4 * C ^ 2 * T / ε₀ + 2 * C
  have hlam_gt : 2 * C < lam := by
    have hpos : 0 < 4 * C ^ 2 * T / ε₀ := by positivity
    dsimp only [lam]; linarith
  have hlam_nn : 0 ≤ lam := by linarith
  refine ⟨lam, hlam_nn, hlam_gt, ?_⟩
  dsimp only
  have hEq26 := inducedSchattenNorm_one_exact_sub_sim_lt hHerm hw_nonneg hw_sum hC hH_le hT hlam_gt
  have hsub_eq : lam - 2 * C = 4 * C ^ 2 * T / ε₀ := by dsimp only [lam]; ring
  have hrhs_eq : 8 * C ^ 2 * T / (lam - 2 * C) = 2 * ε₀ := by
    rw [hsub_eq]
    have h1 : C ≠ 0 := hC.ne'
    have h2 : T ≠ 0 := hT.ne'
    have h3 : ε₀ ≠ 0 := hε₀.ne'
    field_simp [h1, h2, h3]
    ring
  rw [hrhs_eq] at hEq26
  have hdm : ∀ σ, IsDensityMatrix σ →
      IsDensityMatrix (simChannel (fun _ ↦ H)
        (fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)) w continuous_const continuous_const T σ) :=
    fun σ hσ ↦ isDensityMatrix_simChannel_const hHerm hw_nonneg hw_sum hlam_nn hT.le hσ
  have hHermBar : ∀ _s : ℝ, (targetHam w H).IsHermitian := fun _ ↦ isHermitian_targetHam w hHerm
  have hgate_eq : T * (α * lam + β * C) = 4 * α * C ^ 2 * T ^ 2 / ε₀ + (2 * α + β) * C * T := by
    dsimp only [lam]; ring
  have hjump : expectedJumpGateCount w (fun k ↦ lam * w k) α β C T ≤
      4 * α * C ^ 2 * T ^ 2 / ε₀ + (2 * α + β) * C * T := by
    rw [← hgate_eq]
    exact expectedJumpGateCount_balanced_le hw_sum hlam_nn hα hT.le
  have hseg : expectedSegmentGateCount w (fun k ↦ lam * w k) α β C T ≤
      α + 4 * α * C ^ 2 * T ^ 2 / ε₀ + (2 * α + β) * C * T := by
    have h := expectedSegmentGateCount_balanced_le hw_sum hlam_nn hα hT.le (β := β) (C := C)
    linarith [hgate_eq]
  refine ⟨fun σ ↦ compilerChannel_exact_eq_simChannel hHerm hw_nonneg hw_sum hlam_nn T σ,
    hdm, hEq26, ?_, ?_, hjump, hseg⟩
  · intro ψ hψ
    exact pureStateFidelity_error_lt_of_inducedNorm_lt continuous_const hHermBar hdm hEq26 hψ
  · intro σ hσ
    exact rootFidelity_error_lt_of_inducedNorm_lt continuous_const hHermBar hdm hEq26 hσ

/-- **Corollary & Informal Theorem (Unweighted sum `H = ∑_k H_k`)** (`main.tex:161-172, 429-440`):
for Hermitian `H_k` with `c = ∑_k ‖H_k‖_∞ > 0`, `T > 0`, `ε₀ > 0`, `α, β ≥ 0`, renormalizing via
`renormWeights H` and `renormHams H` simulates `∑_k H_k` with strict `< 2 ε₀` trace-norm error and
strict `< ε₀` pure-state and Uhlmann fidelity error, using expected gate count
`Ḡ_jumps ≤ 4 α c² T² / ε₀ + (2 α + β) c T` (and `≤ (6 α + β) c² T² / ε₀` whenever `1 ≤ c T / ε₀`,
with `Ḡ_seg ≤ (7 α + β) c² T² / ε₀` whenever additionally `1 ≤ c T`). -/
theorem corollary_unweighted_sum
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {T ε₀ α β : ℝ} (hc : 0 < renormNormSum H) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let c := renormNormSum H
    let w := renormWeights H
    let Htilde := renormHams H
    ∃ lam : ℝ, 0 ≤ lam ∧ 2 * c < lam ∧
      let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
      let S_T := simChannel (fun _ ↦ Htilde) A w continuous_const continuous_const T
      let E_T := exactChannel (fun _ ↦ ∑ k : κ, H k) T
      (∀ σ, compilerChannelApply (exactSegChannel Htilde) w lam T σ = S_T σ) ∧
      (∀ σ, IsDensityMatrix σ → IsDensityMatrix (S_T σ)) ∧
      inducedSchattenNorm 1 (E_T - S_T) < 2 * ε₀ ∧
      (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
        1 - pureStateFidelity
          (WithLp.toLp 2 (unitaryPropagator (fun _ ↦ ∑ k : κ, H k) T *ᵥ ψ.ofLp))
          (S_T (pureState ψ)) < ε₀) ∧
      (∀ σ : Matrix ι ι ℂ, IsDensityMatrix σ →
        1 - rootFidelity (E_T σ) (S_T σ) < ε₀) ∧
      expectedJumpGateCount w (fun k ↦ lam * w k) α β c T ≤
        4 * α * c ^ 2 * T ^ 2 / ε₀ + (2 * α + β) * c * T ∧
      (1 ≤ c * T / ε₀ →
        expectedJumpGateCount w (fun k ↦ lam * w k) α β c T ≤
          (6 * α + β) * (c ^ 2 * T ^ 2 / ε₀)) ∧
      (1 ≤ c * T → 1 ≤ c * T / ε₀ →
        expectedSegmentGateCount w (fun k ↦ lam * w k) α β c T ≤
          (7 * α + β) * (c ^ 2 * T ^ 2 / ε₀)) := by
  intro c w Htilde
  obtain ⟨lam, hlam_nn, hlam_gt, hcomp, hdm, herr, hpure, hroot, hjump, hseg⟩ :=
    theorem_1_perfect_gates (isHermitian_renormHams hHerm) (renormWeights_nonneg H)
      (renormWeights_sum_eq_one hc) hc (norm_renormHams_le H) hT hε₀ hα (β := β)
  have htarget : targetHam (renormWeights H) (renormHams H) = ∑ k : κ, H k :=
    targetHam_renorm_eq_sum hc
  rw [htarget] at herr hpure hroot
  refine ⟨lam, hlam_nn, hlam_gt, hcomp, hdm, herr, hpure, hroot, hjump, ?_, ?_⟩
  · intro hratio
    have hct_le : c * T ≤ c ^ 2 * T ^ 2 / ε₀ := by
      have h := mul_le_mul_of_nonneg_left hratio (mul_nonneg hc.le hT.le)
      calc c * T = c * T * 1 := by ring
        _ ≤ c * T * (c * T / ε₀) := h
        _ = c ^ 2 * T ^ 2 / ε₀ := by ring
    have hcoef : 0 ≤ 2 * α + β := by linarith
    have h2 : (2 * α + β) * c * T ≤ (2 * α + β) * (c ^ 2 * T ^ 2 / ε₀) := by
      have h := mul_le_mul_of_nonneg_left hct_le hcoef
      linarith
    have h4 : 4 * α * c ^ 2 * T ^ 2 / ε₀ = (4 * α) * (c ^ 2 * T ^ 2 / ε₀) := by ring
    linarith
  · intro hct1 hratio
    have hct_le : c * T ≤ c ^ 2 * T ^ 2 / ε₀ := by
      have h := mul_le_mul_of_nonneg_left hratio (mul_nonneg hc.le hT.le)
      calc c * T = c * T * 1 := by ring
        _ ≤ c * T * (c * T / ε₀) := h
        _ = c ^ 2 * T ^ 2 / ε₀ := by ring
    have hone_le : 1 ≤ c ^ 2 * T ^ 2 / ε₀ := hct1.trans hct_le
    have hcoef : 0 ≤ 2 * α + β := by linarith
    have h2 : (2 * α + β) * c * T ≤ (2 * α + β) * (c ^ 2 * T ^ 2 / ε₀) := by
      have h := mul_le_mul_of_nonneg_left hct_le hcoef
      linarith
    have hα_le : α ≤ α * (c ^ 2 * T ^ 2 / ε₀) := by
      calc α = α * 1 := (mul_one α).symm
        _ ≤ α * (c ^ 2 * T ^ 2 / ε₀) := mul_le_mul_of_nonneg_left hone_le hα
    have h4 : 4 * α * c ^ 2 * T ^ 2 / ε₀ = (4 * α) * (c ^ 2 * T ^ 2 / ε₀) := by ring
    linarith

end Theorem1AndCorollary

/-! ### Section 5.2: Imperfect Gates, Theorem 2, Eq. (35), and Small-Regime Counterexample -/

section ImperfectGateComplexity

/-- Expected imperfect-gate count over jumps (Eq. (32), `main.tex:473`):
`Ḡ_imp = T (α λ + β C) ln (ε₁⁻¹)`. -/
noncomputable def imperfectJumpGateCount (lam α β C T ε₁ : ℝ) : ℝ :=
  T * (α * lam + β * C) * Real.log ε₁⁻¹

/-- Expected imperfect-gate count including the initial segment at `t = 0`:
`Ḡ_imp,seg = (α + T (α λ + β C)) ln (ε₁⁻¹)`. -/
noncomputable def imperfectSegmentGateCount (lam α β C T ε₁ : ℝ) : ℝ :=
  (α + T * (α * lam + β * C)) * Real.log ε₁⁻¹

/-- Paper's Eq. (35) rate choice (`main.tex:500`):
`λ = (4 C² T / ε₀) (1 + (ln (8 C² T² / ε₀))⁻¹) + 2 C`. -/
noncomputable def paperLambda (C T ε₀ : ℝ) : ℝ :=
  (4 * C ^ 2 * T / ε₀) * (1 + (Real.log (8 * C ^ 2 * T ^ 2 / ε₀))⁻¹) + 2 * C

/-- **Eq. (34) equivalence** (`main.tex:484-488`): for `0 < λ`, `0 < T`,
`8 C² T / (λ - 2 C) + λ T ε₁ ≤ 2 ε₀ ↔ ε₁ ≤ (λ T)⁻¹ (2 ε₀ - 8 C² T / (λ - 2 C))`. -/
theorem imperfect_error_constraint_iff {C lam T ε₀ ε₁ : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    8 * C ^ 2 * T / (lam - 2 * C) + lam * T * ε₁ ≤ 2 * ε₀ ↔
      ε₁ ≤ (lam * T)⁻¹ * (2 * ε₀ - 8 * C ^ 2 * T / (lam - 2 * C)) := by
  have hlt : 0 < lam * T := mul_pos hlam hT
  constructor
  · intro h
    have h1 : lam * T * ε₁ ≤ 2 * ε₀ - 8 * C ^ 2 * T / (lam - 2 * C) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlt.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlt.ne', one_mul] at h2
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hlt.le
    rw [← mul_assoc, mul_inv_cancel₀ hlt.ne', one_mul] at h1
    linarith

/-- **Counterexample for the small-`C T` domain of Eq. (35)** (`main.tex:500`):
Eq. (35) requires `8 C² T² / ε₀ > 1` so that `ln(8 C² T² / ε₀) > 0`; at `C = 1, T = 1/4, ε₀ = 1/2`
the denominator `ln(8 C² T² / ε₀) = 0`, and at `C = 1, T = 1, ε₀ = 8 exp(1/2)` Eq. (35) yields
`λ < 2 C` (violating `λ > 2 C` required by Eq. (26) and Eq. (34)). -/
theorem eq35_small_regime_counterexample :
    Real.log (8 * (1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2 / (1 / 2 : ℝ)) = 0 ∧
      paperLambda 1 1 (8 * Real.exp (1 / 2)) < 2 * (1 : ℝ) := by
  constructor
  · norm_num
  · unfold paperLambda
    have harg : 8 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (8 * Real.exp (1 / 2)) = Real.exp (-(1 / 2)) := by
      rw [Real.exp_neg]
      have hpos : Real.exp (1 / 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hpos]
    rw [harg, Real.log_exp]
    have hneg : 4 * (1 : ℝ) ^ 2 * 1 / (8 * Real.exp (1 / 2)) * (1 + (-(1 / 2 : ℝ))⁻¹) < 0 := by
      have hcoef : (1 + (-(1 / 2 : ℝ))⁻¹ : ℝ) = -1 := by norm_num
      rw [hcoef]
      have hpos : 0 < 4 * (1 : ℝ) ^ 2 * 1 / (8 * Real.exp (1 / 2)) := by positivity
      linarith
    linarith

/-- Helper: `2 ≤ u` implies `10 * u ^ 2 ≤ u ^ 6` and `40 * u ^ 4 ≤ u ^ 10`. -/
private theorem poly_bound_of_two_le {u : ℝ} (hu : 2 ≤ u) :
    10 * u ^ 2 ≤ u ^ 6 ∧ 40 * u ^ 4 ≤ u ^ 10 := by
  have hu_nn : 0 ≤ u := by linarith
  have h2 : 4 ≤ u ^ 2 := by nlinarith
  have h4 : 16 ≤ u ^ 4 := by
    calc (16 : ℝ) = 4 * 4 := by norm_num
      _ ≤ u ^ 2 * u ^ 2 := mul_le_mul h2 h2 (by norm_num) (sq_nonneg u)
      _ = u ^ 4 := by ring
  have h6 : 64 ≤ u ^ 6 := by
    calc (64 : ℝ) = 16 * 4 := by norm_num
      _ ≤ u ^ 4 * u ^ 2 := mul_le_mul h4 h2 (by norm_num) (by positivity)
      _ = u ^ 6 := by ring
  constructor
  · calc 10 * u ^ 2 ≤ 16 * u ^ 2 := by linarith [sq_nonneg u]
      _ ≤ u ^ 4 * u ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg u)
      _ = u ^ 6 := by ring
  · have hu4 : 0 ≤ u ^ 4 := by positivity
    calc 40 * u ^ 4 ≤ 64 * u ^ 4 := by linarith
      _ ≤ u ^ 6 * u ^ 4 := mul_le_mul_of_nonneg_right h6 hu4
      _ = u ^ 10 := by ring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Theorem 2 (Imperfect gates)** (`main.tex:503-508`):
for any Hermitian `H_k` (`‖H_k‖_∞ ≤ C`, `0 < C`), probability weights `w` (`0 ≤ w_k, ∑ w_k = 1`),
`T > 0`, `ε₀ > 0`, `α, β ≥ 0` in the asymptotic regime `1 ≤ C T` and `2 ≤ C T / ε₀`, choosing
`λ = 8 C² T / ε₀ + 2 C` and `ε₁ = ε₀ / (1 + λ T) > 0` guarantees that for EVERY continuous,
`1`-norm-contractive, density-matrix-preserving imperfect-gate family `Ψ` with segment error
`≤ ε₁` on `[0, T]`:
* the Algorithm 1 channel `S̃_T` preserves density matrices,
* `‖E_T - S̃_T‖_{1 → 1} < 2 ε₀` strictly, and both pure-state fidelity error and Uhlmann
  root-fidelity error are `< ε₀` strictly,
* the expected gate count satisfies `O(C T (α C T / ε₀ + β) ln(C T / ε₀))` with explicit constants:
  `Ḡ_imp ≤ 54 C T (α C T / ε₀ + β) ln(C T / ε₀)` and
  `Ḡ_imp,seg ≤ 57 C T (α C T / ε₀ + β) ln(C T / ε₀)`. -/
theorem theorem_2_imperfect_gates
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {C T ε₀ α β : ℝ} (hC : 0 < C) (hH_le : ∀ k, ‖H k‖ ≤ C)
    (hT : 0 < T) (hε₀ : 0 < ε₀) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCT1 : 1 ≤ C * T) (hu2 : 2 ≤ C * T / ε₀) :
    ∃ (lam ε₁ : ℝ) (hlam : 0 ≤ lam), 2 * C < lam ∧ 0 < ε₁ ∧
      (∀ (Ψ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
        (hΨ_cont : ∀ k σ, Continuous fun τ ↦ Ψ k τ σ)
        (hΨ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm 1 (Ψ k τ) ≤ 1)
        (_hΨ_dm : ∀ k τ, 0 ≤ τ → ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (Ψ k τ ρ))
        (_hdiff : ∀ k τ, τ ∈ Set.Icc 0 T →
          inducedSchattenNorm 1 (exactSegChannel H k τ - Ψ k τ) ≤ ε₁),
        let S_imp := compilerChannel 1 Ψ w lam T hΨ_cont hΨ_con hw_nonneg hw_sum hlam hT.le
        let E_T := exactChannel (fun _ ↦ targetHam w H) T
        (∀ σ, IsDensityMatrix σ → IsDensityMatrix (S_imp σ)) ∧
        inducedSchattenNorm 1 (E_T - S_imp) < 2 * ε₀ ∧
        (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
          1 - pureStateFidelity
            (WithLp.toLp 2 (unitaryPropagator (fun _ ↦ targetHam w H) T *ᵥ ψ.ofLp))
            (S_imp (pureState ψ)) < ε₀) ∧
        (∀ σ : Matrix ι ι ℂ, IsDensityMatrix σ →
          1 - rootFidelity (E_T σ) (S_imp σ) < ε₀)) ∧
      imperfectJumpGateCount lam α β C T ε₁ ≤
        54 * C * T * (α * C * T / ε₀ + β) * Real.log (C * T / ε₀) ∧
      imperfectSegmentGateCount lam α β C T ε₁ ≤
        57 * C * T * (α * C * T / ε₀ + β) * Real.log (C * T / ε₀) := by
  let lam : ℝ := 8 * C ^ 2 * T / ε₀ + 2 * C
  have hlam_gt : 2 * C < lam := by
    have hpos : 0 < 8 * C ^ 2 * T / ε₀ := by positivity
    dsimp only [lam]; linarith
  have hlam_nn : 0 ≤ lam := by linarith
  let ε₁ : ℝ := ε₀ / (1 + lam * T)
  have hden_pos : 0 < 1 + lam * T := by positivity
  have hε₁_pos : 0 < ε₁ := div_pos hε₀ hden_pos
  have hHermBar : ∀ _s : ℝ, (targetHam w H).IsHermitian := fun _ ↦ isHermitian_targetHam w hHerm
  let u : ℝ := C * T / ε₀
  have hinv_eq : ε₁⁻¹ = 1 / ε₀ + 8 * u ^ 2 + 2 * u := by
    dsimp only [ε₁, lam, u]
    have hε0 : ε₀ ≠ 0 := hε₀.ne'
    field_simp [hε0]
    ring
  have h1_le_u : 1 / ε₀ ≤ u := div_le_div_of_nonneg_right hCT1 hε₀.le
  have hinv_le : ε₁⁻¹ ≤ u ^ 6 := by
    have h1 : ε₁⁻¹ ≤ 8 * u ^ 2 + 3 * u := by linarith
    have h2 : 3 * u ≤ 2 * u ^ 2 := by
      have : 2 * u ≤ u ^ 2 := by nlinarith
      linarith
    exact (h1.trans (by linarith)).trans (poly_bound_of_two_le hu2).1
  have hlog_le : Real.log ε₁⁻¹ ≤ 6 * Real.log u := by
    have h := Real.log_le_log (inv_pos.mpr hε₁_pos) hinv_le
    simpa [Real.log_pow] using h
  have hlog_inv_nn : 0 ≤ Real.log ε₁⁻¹ :=
    Real.log_nonneg (by linarith [div_nonneg zero_le_one hε₀.le, sq_nonneg u, hinv_eq, hu2])
  have hct_nn : 0 ≤ C * T := mul_nonneg hC.le hT.le
  have hct_u : 2 * C * T ≤ C * T * u := by
    have := mul_le_mul_of_nonneg_left hu2 hct_nn
    linarith
  refine ⟨lam, ε₁, hlam_nn, hlam_gt, hε₁_pos, ?_, ?_, ?_⟩
  · intro Ψ hΨ_cont hΨ_con hΨ_dm hdiff
    dsimp only
    have hcomb := inducedSchattenNorm_one_exact_sub_imperfect_lt hHerm hw_nonneg hw_sum hC hH_le hT
      hlam_gt hε₁_pos.le hΨ_cont hΨ_con hdiff
    have herr_eq : 8 * C ^ 2 * T / (lam - 2 * C) + (1 + lam * T) * ε₁ = 2 * ε₀ := by
      have h1 : lam - 2 * C = 8 * C ^ 2 * T / ε₀ := by dsimp only [lam]; ring
      rw [h1]
      dsimp only [ε₁]
      have hC0 : C ≠ 0 := hC.ne'
      have hT0 : T ≠ 0 := hT.ne'
      have hε0 : ε₀ ≠ 0 := hε₀.ne'
      have hd0 : 1 + lam * T ≠ 0 := hden_pos.ne'
      field_simp [hC0, hT0, hε0, hd0]
      ring
    rw [herr_eq] at hcomb
    have hdm : ∀ σ, IsDensityMatrix σ →
        IsDensityMatrix (compilerChannel 1 Ψ w lam T hΨ_cont hΨ_con hw_nonneg hw_sum
          hlam_nn hT.le σ) := fun σ hσ ↦ by
      rw [compilerChannel_apply]
      exact isDensityMatrix_compilerChannelApply hΨ_cont hΨ_con hΨ_dm hw_nonneg hw_sum
        hlam_nn hT.le hσ
    refine ⟨hdm, hcomb, ?_, ?_⟩
    · intro ψ hψ
      exact pureStateFidelity_error_lt_of_inducedNorm_lt continuous_const hHermBar hdm hcomb hψ
    · intro σ hσ
      exact rootFidelity_error_lt_of_inducedNorm_lt continuous_const hHermBar hdm hcomb hσ
  · have hpref : T * (α * lam + β * C) ≤ 9 * C * T * (α * u + β) := by
      have hlam_eq : T * (α * lam + β * C) =
          8 * α * (C * T * u) + α * (2 * C * T) + β * (C * T) := by
        dsimp only [lam, u]; ring
      have hstep : α * (2 * C * T) ≤ α * (C * T * u) := mul_le_mul_of_nonneg_left hct_u hα
      have hβ_le : β * (C * T) ≤ 9 * β * (C * T) := by
        have : 0 ≤ β * (C * T) := mul_nonneg hβ hct_nn
        linarith
      linarith
    unfold imperfectJumpGateCount
    calc T * (α * lam + β * C) * Real.log ε₁⁻¹
        ≤ (9 * C * T * (α * u + β)) * (6 * Real.log u) :=
          mul_le_mul hpref hlog_le hlog_inv_nn (by positivity)
      _ = 54 * C * T * (α * C * T / ε₀ + β) * Real.log (C * T / ε₀) := by
          dsimp only [u]; ring
  · have hpref : α + T * (α * lam + β * C) ≤ (19 / 2) * C * T * (α * u + β) := by
      have h2_le : 2 ≤ C * T * u := by
        calc (2 : ℝ) = 1 * 2 := by norm_num
          _ ≤ (C * T) * u := mul_le_mul hCT1 hu2 (by norm_num) hct_nn
      have hlam_eq : α + T * (α * lam + β * C) =
          α + 8 * α * (C * T * u) + α * (2 * C * T) + β * (C * T) := by
        dsimp only [lam, u]; ring
      have hα1 : α ≤ (1 / 2) * α * (C * T * u) := by
        have h := mul_le_mul_of_nonneg_left h2_le hα
        linarith
      have hα2 : α * (2 * C * T) ≤ α * (C * T * u) := mul_le_mul_of_nonneg_left hct_u hα
      have hβ_le : β * (C * T) ≤ (19 / 2) * β * (C * T) := by
        have : 0 ≤ β * (C * T) := mul_nonneg hβ hct_nn
        linarith
      linarith
    unfold imperfectSegmentGateCount
    calc (α + T * (α * lam + β * C)) * Real.log ε₁⁻¹
        ≤ ((19 / 2) * C * T * (α * u + β)) * (6 * Real.log u) :=
          mul_le_mul hpref hlog_le hlog_inv_nn (by positivity)
      _ = 57 * C * T * (α * C * T / ε₀ + β) * Real.log (C * T / ε₀) := by
          dsimp only [u]; ring

/-- Nonnegativity of `paperLambda C T ε₀` on its domain `Real.exp 1 ≤ 8 C² T² / ε₀`. -/
theorem paperLambda_nonneg {C T ε₀ : ℝ} (hC : 0 < C) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hdom : Real.exp 1 ≤ 8 * C ^ 2 * T ^ 2 / ε₀) :
    0 ≤ paperLambda C T ε₀ := by
  have hL1 : 1 ≤ Real.log (8 * C ^ 2 * T ^ 2 / ε₀) := by
    have h := Real.log_le_log (Real.exp_pos 1) hdom
    rwa [Real.log_exp] at h
  have h1 : 0 < (4 * C ^ 2 * T / ε₀) * (1 + (Real.log (8 * C ^ 2 * T ^ 2 / ε₀))⁻¹) := by
    positivity
  unfold paperLambda
  linarith

/-- **Verification of the paper's exact Eq. (35) `λ` choice** (`main.tex:500-508`):
under the explicit domain conditions `Real.exp 1 ≤ 8 C² T² / ε₀`, `ε₀ ≤ 1`, `1 ≤ C T`, and
`2 ≤ C T / ε₀`, setting `λ = paperLambda C T ε₀` and
`ε₁ = (2 ε₀ - 8 C² T / (λ - 2 C)) / (1 + λ T)` yields strict `< 2 ε₀` trace-norm error, strict
`< ε₀` fidelity errors, and `Ḡ_imp,seg ≤ 95 C T (α C T / ε₀ + β) ln(C T / ε₀)`. -/
theorem theorem_2_paper_lambda
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {C T ε₀ α β : ℝ} (hC : 0 < C) (hH_le : ∀ k, ‖H k‖ ≤ C)
    (hT : 0 < T) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCT1 : 1 ≤ C * T) (hu2 : 2 ≤ C * T / ε₀)
    (hdom : Real.exp 1 ≤ 8 * C ^ 2 * T ^ 2 / ε₀) :
    let lam := paperLambda C T ε₀
    let ε₁ := (2 * ε₀ - 8 * C ^ 2 * T / (lam - 2 * C)) / (1 + lam * T)
    2 * C < lam ∧ 0 < ε₁ ∧
      (∀ (Ψ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))
        (hΨ_cont : ∀ k σ, Continuous fun τ ↦ Ψ k τ σ)
        (hΨ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm 1 (Ψ k τ) ≤ 1)
        (_hΨ_dm : ∀ k τ, 0 ≤ τ → ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (Ψ k τ ρ))
        (_hdiff : ∀ k τ, τ ∈ Set.Icc 0 T →
          inducedSchattenNorm 1 (exactSegChannel H k τ - Ψ k τ) ≤ ε₁),
        let S_imp := compilerChannel 1 Ψ w lam T hΨ_cont hΨ_con hw_nonneg hw_sum
          (paperLambda_nonneg hC hT hε₀ hdom) hT.le
        let E_T := exactChannel (fun _ ↦ targetHam w H) T
        inducedSchattenNorm 1 (E_T - S_imp) < 2 * ε₀ ∧
        (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
          1 - pureStateFidelity
            (WithLp.toLp 2 (unitaryPropagator (fun _ ↦ targetHam w H) T *ᵥ ψ.ofLp))
            (S_imp (pureState ψ)) < ε₀) ∧
        (∀ σ : Matrix ι ι ℂ, IsDensityMatrix σ →
          1 - rootFidelity (E_T σ) (S_imp σ) < ε₀)) ∧
      imperfectSegmentGateCount lam α β C T ε₁ ≤
        95 * C * T * (α * C * T / ε₀ + β) * Real.log (C * T / ε₀) := by
  intro lam ε₁
  let L : ℝ := Real.log (8 * C ^ 2 * T ^ 2 / ε₀)
  have hL1 : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) hdom
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLinv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hlam_gt : 2 * C < lam := by
    have h1 : 0 < (4 * C ^ 2 * T / ε₀) * (1 + L⁻¹) := by positivity
    dsimp only [lam, paperLambda, L]; linarith
  have hlam_nn : 0 ≤ lam := paperLambda_nonneg hC hT hε₀ hdom
  have hden_pos : 0 < 1 + lam * T := by positivity
  have hrem_eq : 2 * ε₀ - 8 * C ^ 2 * T / (lam - 2 * C) = 2 * ε₀ / (L + 1) := by
    have hsub : lam - 2 * C = (4 * C ^ 2 * T / ε₀) * (1 + L⁻¹) := by
      dsimp only [lam, paperLambda, L]; ring
    rw [hsub]
    have hC0 : C ≠ 0 := hC.ne'
    have hT0 : T ≠ 0 := hT.ne'
    have hε0 : ε₀ ≠ 0 := hε₀.ne'
    have hL0 : L ≠ 0 := hL_pos.ne'
    have hL1_0 : L + 1 ≠ 0 := by linarith
    have h1L0 : 1 + L⁻¹ ≠ 0 := by positivity
    field_simp [hC0, hT0, hε0, hL0, hL1_0, h1L0]
    ring
  have hε₁_eq : ε₁ = 2 * ε₀ / ((L + 1) * (1 + lam * T)) := by
    dsimp only [ε₁]
    rw [hrem_eq, div_div]
  have hε₁_pos : 0 < ε₁ := by rw [hε₁_eq]; positivity
  have hHermBar : ∀ _s : ℝ, (targetHam w H).IsHermitian := fun _ ↦ isHermitian_targetHam w hHerm
  refine ⟨hlam_gt, hε₁_pos, ?_, ?_⟩
  · intro Ψ hΨ_cont hΨ_con hΨ_dm hdiff
    dsimp only
    have hcomb := inducedSchattenNorm_one_exact_sub_imperfect_lt hHerm hw_nonneg hw_sum hC hH_le hT
      hlam_gt hε₁_pos.le hΨ_cont hΨ_con hdiff
    have herr_eq : 8 * C ^ 2 * T / (lam - 2 * C) + (1 + lam * T) * ε₁ = 2 * ε₀ := by
      dsimp only [ε₁]
      rw [mul_div_cancel₀ _ hden_pos.ne']
      ring
    rw [herr_eq] at hcomb
    have hdm : ∀ σ, IsDensityMatrix σ →
        IsDensityMatrix (compilerChannel 1 Ψ w lam T hΨ_cont hΨ_con hw_nonneg hw_sum
          hlam_nn hT.le σ) := fun σ hσ ↦ by
      rw [compilerChannel_apply]
      exact isDensityMatrix_compilerChannelApply hΨ_cont hΨ_con hΨ_dm hw_nonneg hw_sum
        hlam_nn hT.le hσ
    refine ⟨hcomb, ?_, ?_⟩
    · intro ψ hψ
      exact pureStateFidelity_error_lt_of_inducedNorm_lt continuous_const hHermBar hdm hcomb hψ
    · intro σ hσ
      exact rootFidelity_error_lt_of_inducedNorm_lt continuous_const hHermBar hdm hcomb hσ
  · let u : ℝ := C * T / ε₀
    have hct_nn : 0 ≤ C * T := mul_nonneg hC.le hT.le
    have hu_nn : 0 ≤ u := div_nonneg hct_nn hε₀.le
    have hlam_le : lam ≤ 8 * C ^ 2 * T / ε₀ + 2 * C := by
      have h1 : (4 * C ^ 2 * T / ε₀) * (1 + L⁻¹) ≤ (4 * C ^ 2 * T / ε₀) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (4 * C ^ 2 * T / ε₀) * 2 = 8 * C ^ 2 * T / ε₀ := by ring
      dsimp only [lam, paperLambda]
      dsimp only [L] at h1
      linarith
    have hL_le : L + 1 ≤ 8 * u ^ 2 := by
      have harg_pos : 0 < 8 * C ^ 2 * T ^ 2 / ε₀ := by positivity
      have hlog_le := Real.log_le_sub_one_of_pos harg_pos
      have harg_eq : 8 * C ^ 2 * T ^ 2 / ε₀ = 8 * ε₀ * u ^ 2 := by
        dsimp only [u]; field_simp [hε₀.ne']
      have harg_le : 8 * C ^ 2 * T ^ 2 / ε₀ ≤ 8 * u ^ 2 := by
        rw [harg_eq]
        have h := mul_le_mul_of_nonneg_right hε₀_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
          (sq_nonneg u))
        linarith
      dsimp only [L]; linarith
    have h1_le_u : 1 / ε₀ ≤ u := div_le_div_of_nonneg_right hCT1 hε₀.le
    have hhalf_le : (1 + lam * T) / (2 * ε₀) ≤ 5 * u ^ 2 := by
      have hmul : 1 + lam * T ≤ 1 + (8 * C ^ 2 * T / ε₀ + 2 * C) * T := by
        have := mul_le_mul_of_nonneg_right hlam_le hT.le
        linarith
      have hnum : (1 + lam * T) / ε₀ ≤ 1 / ε₀ + 8 * u ^ 2 + 2 * u := by
        have hdiv := div_le_div_of_nonneg_right hmul hε₀.le
        refine hdiv.trans_eq ?_
        dsimp only [u]; field_simp [hε₀.ne']; ring
      have h3u : 3 * u ≤ 2 * u ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hu2 hu_nn
        linarith
      have h1 : (1 + lam * T) / ε₀ ≤ 10 * u ^ 2 := by linarith
      have h2 : (1 + lam * T) / (2 * ε₀) = ((1 + lam * T) / ε₀) / 2 := by ring
      linarith
    have hinv_eq : ε₁⁻¹ = (L + 1) * ((1 + lam * T) / (2 * ε₀)) := by
      rw [hε₁_eq, inv_div]; ring
    have hinv_ge_one : 1 ≤ ε₁⁻¹ := by
      rw [hinv_eq]
      have hA : 2 ≤ L + 1 := by linarith
      have hB : 1 / 2 ≤ (1 + lam * T) / (2 * ε₀) := by
        have h1 : 1 ≤ (1 + lam * T) / ε₀ := by
          have : ε₀ ≤ 1 + lam * T := by linarith [mul_nonneg hlam_nn hT.le]
          exact (one_le_div hε₀).mpr this
        linarith [show (1 + lam * T) / (2 * ε₀) = ((1 + lam * T) / ε₀) / 2 by ring]
      calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
        _ ≤ (L + 1) * ((1 + lam * T) / (2 * ε₀)) :=
          mul_le_mul hA hB (by norm_num) (by linarith)
    have hinv_le : ε₁⁻¹ ≤ u ^ 10 := by
      have hprod : ε₁⁻¹ ≤ (8 * u ^ 2) * (5 * u ^ 2) := by
        rw [hinv_eq]
        exact mul_le_mul hL_le hhalf_le (by positivity) (by positivity)
      have h40_eq : (8 * u ^ 2) * (5 * u ^ 2) = 40 * u ^ 4 := by ring
      rw [h40_eq] at hprod
      exact hprod.trans (poly_bound_of_two_le hu2).2
    have hlog_le : Real.log ε₁⁻¹ ≤ 10 * Real.log u := by
      have h := Real.log_le_log (inv_pos.mpr hε₁_pos) hinv_le
      simpa [Real.log_pow] using h
    have hpref : α + T * (α * lam + β * C) ≤ (19 / 2) * C * T * (α * u + β) := by
      have hstep1 : α + T * (α * lam + β * C) ≤
          α + T * (α * (8 * C ^ 2 * T / ε₀ + 2 * C) + β * C) := by
        have h1 := mul_le_mul_of_nonneg_left hlam_le hα
        have h2 := mul_le_mul_of_nonneg_left (add_le_add_right h1 (β * C)) hT.le
        linarith
      have hct_u : 2 * C * T ≤ C * T * u := by
        have := mul_le_mul_of_nonneg_left hu2 hct_nn
        linarith
      have h2_le : 2 ≤ C * T * u := by
        calc (2 : ℝ) = 1 * 2 := by norm_num
          _ ≤ (C * T) * u := mul_le_mul hCT1 hu2 (by norm_num) hct_nn
      have hlam_eq : α + T * (α * (8 * C ^ 2 * T / ε₀ + 2 * C) + β * C) =
          α + 8 * α * (C * T * u) + α * (2 * C * T) + β * (C * T) := by
        dsimp only [u]; ring
      have hα1 : α ≤ (1 / 2) * α * (C * T * u) := by
        have h := mul_le_mul_of_nonneg_left h2_le hα
        linarith
      have hα2 : α * (2 * C * T) ≤ α * (C * T * u) := mul_le_mul_of_nonneg_left hct_u hα
      have hβ_le : β * (C * T) ≤ (19 / 2) * β * (C * T) := by
        have : 0 ≤ β * (C * T) := mul_nonneg hβ hct_nn
        linarith
      linarith
    unfold imperfectSegmentGateCount
    have hlog_inv_nn : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg hinv_ge_one
    calc (α + T * (α * lam + β * C)) * Real.log ε₁⁻¹
        ≤ ((19 / 2) * C * T * (α * u + β)) * (10 * Real.log u) :=
          mul_le_mul hpref hlog_le hlog_inv_nn (by positivity)
      _ = 95 * C * T * (α * C * T / ε₀ + β) * Real.log (C * T / ε₀) := by
          dsimp only [u]; ring

end ImperfectGateComplexity

/-! ### Joint Non-Vacuity Witnesses (Non-Commuting 1-Qubit Pauli-X / Pauli-Z System) -/

section NonVacuityWitnesses

/-- 1-qubit Pauli-`X` matrix `!![0, 1; 1, 0]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- 1-qubit Pauli-`Z` matrix `!![1, 0; 0, -1]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Pauli-`X` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

/-- Pauli-`Z` is Hermitian. -/
theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-- Pauli-`X` and Pauli-`Z` genuinely do not commute (`X Z ≠ Z X`). -/
theorem pauliX_mul_pauliZ_ne_comm : pauliX * pauliZ ≠ pauliZ * pauliX := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Pauli-`X` is unitary (`X² = I`). -/
theorem pauliX_mem_unitaryGroup : pauliX ∈ unitaryGroup (Fin 2) ℂ := by
  apply pauliX_isHermitian.mem_unitaryGroup_of_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli-`Z` is unitary (`Z² = I`). -/
theorem pauliZ_mem_unitaryGroup : pauliZ ∈ unitaryGroup (Fin 2) ℂ := by
  apply pauliZ_isHermitian.mem_unitaryGroup_of_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem l2OpNorm_le_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have h := (unitaryToLinearIsometryEquiv U hU).norm_map x
  have hcoe := LinearMap.congr_fun (coe_unitaryToLinearIsometryEquiv U hU) x
  have heq : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U) x =
      (unitaryToLinearIsometryEquiv U hU) x := hcoe.symm
  rw [heq, h]

/-- Pauli-`X` has `ℓ²` operator norm at most `1`. -/
theorem norm_pauliX_le_one : ‖pauliX‖ ≤ 1 :=
  l2OpNorm_le_one_of_mem_unitaryGroup pauliX_mem_unitaryGroup

/-- Pauli-`Z` has `ℓ²` operator norm at most `1`. -/
theorem norm_pauliZ_le_one : ‖pauliZ‖ ≤ 1 :=
  l2OpNorm_le_one_of_mem_unitaryGroup pauliZ_mem_unitaryGroup

/-- Computational basis state `|0⟩ ∈ ℂ²`. -/
noncomputable def ketZero : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- `|0⟩` is a unit vector (`‖|0⟩‖ = 1`). -/
theorem norm_ketZero : ‖ketZero‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [ketZero, Fin.sum_univ_two]

/-- **Joint non-vacuity witness for Theorems 1–2, Corollary, Eq. (24), and Eq. (26)**:
on the genuinely non-commuting 2-term 1-qubit Hamiltonian `H = (1/2) X + (1/2) Z` (`X Z ≠ Z X`)
with `C = 1, T = 2, ε₀ = 1/2, α = 1, β = 1` and initial state `|0⟩`, ALL hypotheses of Theorem 1,
Corollary, Theorem 2 (including `paperLambda` Eq. (35)), Eq. (24), and Eq. (26) hold jointly and
unconditionally under standard Lean axioms. -/
theorem pauliXZ_joint_nonvacuity_witness :
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliZ]
    let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let C : ℝ := 1
    let T : ℝ := 2
    let ε₀ : ℝ := 1 / 2
    let α : ℝ := 1
    let β : ℝ := 1
    pauliX * pauliZ ≠ pauliZ * pauliX ∧
    (∀ k, (H k).IsHermitian) ∧
    (∀ k, 0 ≤ w k) ∧ (∑ k : Fin 2, w k = 1) ∧
    (∀ k, ‖H k‖ ≤ C) ∧
    0 < renormNormSum H ∧
    1 ≤ C * T ∧ 2 ≤ C * T / ε₀ ∧ Real.exp 1 ≤ 8 * C ^ 2 * T ^ 2 / ε₀ ∧
    ‖ketZero‖ = 1 ∧
    (∃ lam : ℝ, 0 ≤ lam ∧ 2 * C < lam ∧
      inducedSchattenNorm 1
        (exactChannel (fun _ ↦ targetHam w H) T -
          simChannel (fun _ ↦ H) (fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)) w
            continuous_const continuous_const T) < 2 * ε₀ ∧
      expectedJumpGateCount w (fun k ↦ lam * w k) α β C T ≤
        4 * α * C ^ 2 * T ^ 2 / ε₀ + (2 * α + β) * C * T) ∧
    (∃ lam ε₁ : ℝ, 0 ≤ lam ∧ 2 * C < lam ∧ 0 < ε₁ ∧
      imperfectSegmentGateCount lam α β C T ε₁ ≤
        57 * C * T * (α * C * T / ε₀ + β) * Real.log (C * T / ε₀)) := by
  dsimp only
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliZ]
  let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hHerm : ∀ k : Fin 2, (H k).IsHermitian := fun k ↦ by
    fin_cases k
    · exact pauliX_isHermitian
    · exact pauliZ_isHermitian
  have hw_nn : ∀ k : Fin 2, 0 ≤ w k := fun _ ↦ by norm_num [w]
  have hw_sum : ∑ k : Fin 2, w k = 1 := by norm_num [w, Fin.sum_univ_two]
  have hH_le : ∀ k : Fin 2, ‖H k‖ ≤ (1 : ℝ) := fun k ↦ by
    fin_cases k
    · exact norm_pauliX_le_one
    · exact norm_pauliZ_le_one
  have hc_pos : 0 < renormNormSum H := by
    have hX_ne : pauliX ≠ 0 := by
      intro h
      have h01 := congrFun (congrFun h 0) 1
      simp [pauliX] at h01
    have hX_pos : 0 < ‖pauliX‖ := norm_pos_iff.mpr hX_ne
    have hZ_nn : 0 ≤ ‖pauliZ‖ := norm_nonneg _
    change 0 < ∑ k : Fin 2, ‖H k‖
    rw [Fin.sum_univ_two]
    exact add_pos_of_pos_of_nonneg hX_pos hZ_nn
  have hexp_le : Real.exp 1 ≤ 8 * (1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 / (1 / 2 : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have h3 : Real.exp (1 : ℝ) ≤ 4 := by
      have hsq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      exact (mul_le_mul h2 h2 (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num)
    linarith
  obtain ⟨lam1, hlam1_nn, hlam1_gt, _, _, herr1, _, _, hjump1, _⟩ :=
    theorem_1_perfect_gates hHerm hw_nn hw_sum zero_lt_one hH_le
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one (β := 1)
  obtain ⟨lam2, ε₁, hlam2_nn, hlam2_gt, hε₁_pos, _, _, hseg2⟩ :=
    theorem_2_imperfect_gates hHerm hw_nn hw_sum zero_lt_one hH_le
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one zero_le_one
      (by norm_num) (by norm_num)
  exact ⟨pauliX_mul_pauliZ_ne_comm, hHerm, hw_nn, hw_sum, hH_le, hc_pos,
    by norm_num, by norm_num, hexp_le, norm_ketZero,
    ⟨lam1, hlam1_nn, hlam1_gt, herr1, hjump1⟩,
    ⟨lam2, ε₁, hlam2_nn, hlam2_gt, hε₁_pos, hseg2⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2411_06485
