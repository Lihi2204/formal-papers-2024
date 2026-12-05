module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.Defs
public import Papers.arxiv_2403_09033.NoiseLevel

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Papers.arxiv_2403_09033.Bisimulation
import Papers.arxiv_2403_09033.L1EstAux
import Papers.arxiv_2403_09033.L1EstLower
import Papers.arxiv_2403_09033.L1EstUpper
import Papers.arxiv_2403_09033.Learning
import Papers.arxiv_2403_09033.WhiteNoiseBase

/-!
# Diamond Distance Identity and Estimation for Pauli Channels (Corollaries 4 & 6)

This module formalizes Section 3.4 of Xuan Du Trinh and Nengkun Yu,
*"Adaptivity is not helpful for Pauli channel learning"* (`arXiv:2403.09033`):

## Main definitions

- `TwoChannelAdaptiveAlgorithm`: General finite-ancilla adaptive quantum circuits with `M₁` queries
  to Pauli channel `𝒫₁` and `M₂` queries to Pauli channel `𝒫₂` in an arbitrary schedule.
- `twoChannelClassicalPostProcess`, `nonAdaptiveTwoChannelBellAlgorithm`: Exact classical
  simulation of arbitrary two-channel adaptive circuits and non-adaptive Bell-measurement
  realization of arbitrary paired classical estimators.
- `IsPauliDiamondEstimator`: Formal specification for estimating `‖𝒫₁ - 𝒫₂‖_⋄` to within `< ε`
  with failure probability at most `δ`.

## Main results

- `diamondDist_pauliChannel`: Exact Magesan–Gambetta–Emerson identity (`main.tex:645`)
  `‖𝒫₁ - 𝒫₂‖_⋄ = ℓ₁(P₁, P₂)` proved directly from the `Matrix.traceNorm` definition.
- `abs_diamondDist_pauliChannel_sub_le`, `abs_lpDist_one_sub_le`: Triangle-inequality reduction
  from empirical channel learning to diamond-distance estimation (`main.tex:650`).
- `twoChannel_outputDist_eq_iid_bind`, `nonAdaptiveTwoChannelBellAlgorithm_outputDist`,
  `twoChannel_adaptivity_not_helpful`: Two-channel Bell bisimulation and non-adaptivity.
- `corollary4_6_pauli_diamond_upper`, `corollary4_6_pauli_diamond_lower`,
  `corollary4_6_pauli_diamond_estimation`: Optimal `Θ(4^n / (n ε²))` query complexity for Pauli
  channel diamond-distance estimation (Corollaries 4 & 6, `main.tex:249-252, 667-674`).
- `pauli_diamond_concrete_witness`, `pauli_specifications_jointly_inhabited`: Public unconditional
  non-degenerate joint non-vacuity witnesses on `2`-qubit and high-dimensional Pauli channels.
-/

namespace Papers.arxiv_2403_09033

public section

open scoped BigOperators ComplexOrder Matrix Kronecker ENNReal
open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF

/-! ### Part 1: Magesan–Gambetta–Emerson diamond-distance identity (`main.tex:645, 650`) -/

private lemma traceNorm_sum_le {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma traceNorm_eq_one_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : ρ.traceNorm = 1 := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have hnn : ∀ i : ι, 0 ≤ hH.eigenvalues i := fun i => hρ.posSemidef.eigenvalues_nonneg i
  have htr : ρ.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) := by
    simpa [RCLike.ofReal_eq_complex_ofReal] using hH.trace_eq_sum_eigenvalues
  rw [hρ.trace_eq_one] at htr
  have hre : (∑ i : ι, hH.eigenvalues i) = 1 := by
    have := congrArg Complex.re htr.symm
    simpa using this
  calc ∑ i : ι, |hH.eigenvalues i|
      = ∑ i : ι, hH.eigenvalues i := Finset.sum_congr rfl fun i _ => abs_of_nonneg (hnn i)
    _ = 1 := hre

private lemma submatrix_mul_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix κ κ ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private lemma trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℂ) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private lemma pureState_nBellState_mul (n : ℕ) (i j : Fin n → Fin 4) :
    pureState (nBellState n i) * pureState (nBellState n j) =
      if i = j then pureState (nBellState n i) else 0 := by
  ext p q
  have hmul : (pureState (nBellState n i) * pureState (nBellState n j)) p q =
      (star (nBellState n i).ofLp ⬝ᵥ (nBellState n j).ofLp) *
        ((nBellState n i).ofLp p * star ((nBellState n j).ofLp q)) := by
    simp only [Matrix.mul_apply, pureState_apply, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by simp only [Pi.star_apply]; ring
  rw [hmul, star_nBellState_dotProduct]
  by_cases hij : i = j
  · subst hij; simp [pureState_apply]
  · simp [hij]

private lemma extendChannel_pauliChannel_sub_traceNorm_le {n d : ℕ}
    (P₁ P₂ : PMF (Fin n → Fin 4))
    (χ : Matrix (Fin d × (Fin n → Bool)) (Fin d × (Fin n → Bool)) ℂ) (hχ : IsDensityMatrix χ) :
    (extendChannel (Fin d) (pauliChannelLin P₁ - pauliChannelLin P₂) χ).traceNorm ≤
      lpDist 1 P₁ P₂ := by
  rw [extendChannel_sub, extendChannel_pauliChannel, extendChannel_pauliChannel,
    ← Finset.sum_sub_distrib]
  have hrew : (∑ i : Fin n → Fin 4,
      (((P₁ i).toReal : ℂ) •
          (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ nPauliOp n i) * χ *
            ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ nPauliOp n i)ᴴ) -
        ((P₂ i).toReal : ℂ) •
          (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ nPauliOp n i) * χ *
            ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ nPauliOp n i)ᴴ))) =
      ∑ i : Fin n → Fin 4, ((((P₁ i).toReal - (P₂ i).toReal : ℝ) : ℂ) •
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ nPauliOp n i) * χ *
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ nPauliOp n i)ᴴ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, Complex.ofReal_sub]
  rw [hrew, lpDist_one_eq]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hU := one_kronecker_nPauliOp_mem_unitaryGroup (Fin d) i
  have hV : (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ nPauliOp n i)ᴴ *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ nPauliOp n i)) = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [Matrix.traceNorm_isometry_conj hV, traceNorm_eq_one_of_isDensityMatrix hχ, mul_one]

/-- **Magesan–Gambetta–Emerson Diamond Distance Identity (`main.tex:645`)**:
For any two `n`-qubit Pauli channels `𝒫₁, 𝒫₂` with error distributions `P₁, P₂`,
their diamond distance equals the `ℓ₁` distance `∑ i, |P₁(i) - P₂(i)|`. -/
theorem diamondDist_pauliChannel {n : ℕ} (P₁ P₂ : PMF (Fin n → Fin 4)) :
    diamondDist (pauliChannelLin P₁) (pauliChannelLin P₂) = lpDist 1 P₁ P₂ := by
  rw [diamondDist_eq_iSup]
  have hbd_inner : ∀ d : ℕ,
      (⨆ χ : {ρ : Matrix (Fin d × (Fin n → Bool)) (Fin d × (Fin n → Bool)) ℂ //
          IsDensityMatrix ρ},
        (extendChannel (Fin d) (pauliChannelLin P₁ - pauliChannelLin P₂) χ.1).traceNorm) ≤
      lpDist 1 P₁ P₂ := fun d => by
    by_cases hne : Nonempty
        {ρ : Matrix (Fin d × (Fin n → Bool)) (Fin d × (Fin n → Bool)) ℂ // IsDensityMatrix ρ}
    · exact ciSup_le fun χ => extendChannel_pauliChannel_sub_traceNorm_le P₁ P₂ χ.1 χ.2
    · have : IsEmpty
          {ρ : Matrix (Fin d × (Fin n → Bool)) (Fin d × (Fin n → Bool)) ℂ // IsDensityMatrix ρ} :=
        not_nonempty_iff.mp hne
      rw [Real.iSup_of_isEmpty]
      exact lpDist_nonneg 1 P₁ P₂
  have hbdd_outer : BddAbove (Set.range fun d : ℕ =>
      ⨆ χ : {ρ : Matrix (Fin d × (Fin n → Bool)) (Fin d × (Fin n → Bool)) ℂ //
          IsDensityMatrix ρ},
        (extendChannel (Fin d) (pauliChannelLin P₁ - pauliChannelLin P₂) χ.1).traceNorm) :=
    ⟨lpDist 1 P₁ P₂, by rintro _ ⟨d, rfl⟩; exact hbd_inner d⟩
  apply le_antisymm
  · exact ciSup_le hbd_inner
  · -- Lower bound: evaluate on the maximally entangled input at ancilla dimension `d = 2^n`.
    let d : ℕ := 2 ^ n
    have hcard : Fintype.card (Fin d) = Fintype.card (Fin n → Bool) := by simp [d]
    let e : Fin d ≃ (Fin n → Bool) := Fintype.equivOfCardEq hcard
    let eProd : (Fin d × (Fin n → Bool)) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
      e.prodCongr (Equiv.refl (Fin n → Bool))
    let χ₀ : Matrix (Fin d × (Fin n → Bool)) (Fin d × (Fin n → Bool)) ℂ :=
      (pureState (maxEntangled (Fin n → Bool))).submatrix eProd eProd
    have hmax_dens : IsDensityMatrix (pureState (maxEntangled (Fin n → Bool))) :=
      isDensityMatrix_pureState (norm_maxEntangled (ι := Fin n → Bool))
    have hχ₀ : IsDensityMatrix χ₀ :=
      ⟨hmax_dens.posSemidef.submatrix eProd,
        by rw [trace_submatrix_equiv, hmax_dens.trace_eq_one]⟩
    have hbdd_d : BddAbove (Set.range fun
        χ : {ρ : Matrix (Fin d × (Fin n → Bool)) (Fin d × (Fin n → Bool)) ℂ //
          IsDensityMatrix ρ} =>
        (extendChannel (Fin d) (pauliChannelLin P₁ - pauliChannelLin P₂) χ.1).traceNorm) :=
      ⟨lpDist 1 P₁ P₂, by
        rintro _ ⟨χ, rfl⟩
        exact extendChannel_pauliChannel_sub_traceNorm_le P₁ P₂ χ.1 χ.2⟩
    let Δ₀ : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
      ∑ i : Fin n → Fin 4,
        ((((P₁ i).toReal - (P₂ i).toReal : ℝ) : ℂ) • pureState (nBellState n i))
    have hΔ_eq : extendChannel (Fin d) (pauliChannelLin P₁ - pauliChannelLin P₂) χ₀ =
        Δ₀.submatrix eProd eProd := by
      have hext : extendChannel (Fin d) (pauliChannelLin P₁ - pauliChannelLin P₂) χ₀ =
          (extendChannel (Fin n → Bool) (pauliChannelLin P₁ - pauliChannelLin P₂)
            (pureState (maxEntangled (Fin n → Bool)))).submatrix eProd eProd := by
        ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
        rw [extendChannel_apply, Matrix.submatrix_apply, extendChannel_apply]
        rfl
      rw [hext]
      congr 1
      rw [extendChannel_sub, extendChannel_pauliChannel, extendChannel_pauliChannel,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pureState_nBellState_eq, ← sub_smul, Complex.ofReal_sub]
    let sgn : (Fin n → Fin 4) → ℂ := fun i =>
      if (P₂ i).toReal ≤ (P₁ i).toReal then 1 else -1
    let U₀ : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
      ∑ i : Fin n → Fin 4, sgn i • pureState (nBellState n i)
    have hU₀_herm : U₀ᴴ = U₀ := by
      dsimp only [U₀]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul,
        (isDensityMatrix_pureState (norm_nBellState n i)).posSemidef.isHermitian.eq]
      congr 1
      dsimp only [sgn]; split_ifs <;> simp
    have hU₀_sq : U₀ᴴ * U₀ = 1 := by
      rw [hU₀_herm]
      dsimp only [U₀]
      rw [Finset.sum_mul]
      have hterm : ∀ i : Fin n → Fin 4,
          (sgn i • pureState (nBellState n i)) *
            (∑ j : Fin n → Fin 4, sgn j • pureState (nBellState n j)) =
          pureState (nBellState n i) := fun i => by
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pureState_nBellState_mul]
          have h1 : sgn i * sgn i = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          simp [h1]
        · intro j _ hj
          rw [Matrix.smul_mul, Matrix.mul_smul, pureState_nBellState_mul]
          simp [hj.symm]
        · simp
      simp_rw [hterm]
      exact sum_pureState_nBellState n
    let U : Matrix (Fin d × (Fin n → Bool)) (Fin d × (Fin n → Bool)) ℂ := U₀.submatrix eProd eProd
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin d × (Fin n → Bool)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      change (U₀.submatrix eProd eProd)ᴴ * U₀.submatrix eProd eProd = 1
      have hc : (U₀.submatrix eProd eProd)ᴴ = U₀ᴴ.submatrix eProd eProd := rfl
      rw [hc, submatrix_mul_submatrix, hU₀_sq]
      ext p q
      simp [Matrix.one_apply, eProd.injective.eq_iff]
    have htr_eq : (Uᴴ * (Δ₀.submatrix eProd eProd)).trace.re = lpDist 1 P₁ P₂ := by
      have hc : Uᴴ = U₀ᴴ.submatrix eProd eProd := rfl
      rw [hc, submatrix_mul_submatrix, trace_submatrix_equiv, hU₀_herm]
      have hprod : U₀ * Δ₀ = ∑ i : Fin n → Fin 4,
          (sgn i * (((P₁ i).toReal - (P₂ i).toReal : ℝ) : ℂ)) • pureState (nBellState n i) := by
        dsimp only [U₀, Δ₀]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pureState_nBellState_mul]
          simp
        · intro j _ hj
          rw [Matrix.smul_mul, Matrix.mul_smul, pureState_nBellState_mul]
          simp [hj.symm]
        · simp
      rw [hprod, Matrix.trace_sum, Complex.re_sum, lpDist_one_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul, trace_pureState, norm_nBellState]
      simp only [one_pow, Complex.ofReal_one, mul_one, sgn]
      split_ifs with hle
      · rw [one_mul, Complex.ofReal_re, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_re,
          abs_of_neg (sub_neg.mpr (not_le.mp hle))]
    have hle_d : lpDist 1 P₁ P₂ ≤
        (extendChannel (Fin d) (pauliChannelLin P₁ - pauliChannelLin P₂) χ₀).traceNorm := by
      rw [hΔ_eq, ← htr_eq]
      exact Matrix.re_trace_conjTranspose_mul_le_traceNorm (Δ₀.submatrix eProd eProd) U hU_mem
    exact hle_d.trans ((le_ciSup hbdd_d ⟨χ₀, hχ₀⟩).trans (le_ciSup hbdd_outer d))

/-- **Triangle-inequality reduction (`main.tex:650`)**:
`|ℓ₁(P₁, P₂) - ℓ₁(Q₁, Q₂)| ≤ ℓ₁(P₁, Q₁) + ℓ₁(P₂, Q₂)`. -/
theorem abs_lpDist_one_sub_le {α : Type*} [Fintype α] (P₁ P₂ Q₁ Q₂ : PMF α) :
    |lpDist 1 P₁ P₂ - lpDist 1 Q₁ Q₂| ≤ lpDist 1 P₁ Q₁ + lpDist 1 P₂ Q₂ :=
  abs_lpDist_sub_le le_rfl P₁ P₂ Q₁ Q₂

/-- **Diamond-distance triangle reduction (`main.tex:650`)**:
`|‖𝒫₁ - 𝒫₂‖_⋄ - ‖𝒬₁ - 𝒬₂‖_⋄| ≤ ℓ₁(P₁, Q₁) + ℓ₁(P₂, Q₂)`. -/
theorem abs_diamondDist_pauliChannel_sub_le {n : ℕ} (P₁ P₂ Q₁ Q₂ : PMF (Fin n → Fin 4)) :
    |diamondDist (pauliChannelLin P₁) (pauliChannelLin P₂) -
      diamondDist (pauliChannelLin Q₁) (pauliChannelLin Q₂)| ≤
      lpDist 1 P₁ Q₁ + lpDist 1 P₂ Q₂ := by
  rw [diamondDist_pauliChannel, diamondDist_pauliChannel]
  exact abs_lpDist_one_sub_le P₁ P₂ Q₁ Q₂

/-! ### Part 2: Two-channel adaptive quantum algorithms and Bell bisimulation -/

/-- A general finite-ancilla adaptive quantum algorithm making `M₁` queries to an unknown
`n`-qubit Pauli channel `𝒫₁` and `M₂` queries to an unknown `n`-qubit Pauli channel `𝒫₂` in an
arbitrary interleaved schedule `which : Fin (M₁ + M₂) → Bool` (`false` queries `𝒫₁`, `true`
queries `𝒫₂`), with arbitrary CPTP channels between queries and a final POVM on `Ω`. -/
structure TwoChannelAdaptiveAlgorithm (n M₁ M₂ : ℕ) (Ω : Type*) [Fintype Ω] where
  /-- Dimension of the ancillary register. -/
  ancillaDim : ℕ
  /-- The ancillary space is nontrivial (`ancillaDim > 0`). -/
  ancillaDim_pos : 0 < ancillaDim
  /-- Initial joint density matrix on ancilla + `n`-qubit system. -/
  initState : Matrix (Fin ancillaDim × (Fin n → Bool)) (Fin ancillaDim × (Fin n → Bool)) ℂ
  /-- Proof that `initState` is a valid density matrix. -/
  initState_isDensity : IsDensityMatrix initState
  /-- Query schedule: `false` applies `𝒫₁` (`M₁` times), `true` applies `𝒫₂` (`M₂` times). -/
  which : Fin (M₁ + M₂) → Bool
  /-- Exactly `M₁` slots in the schedule query `𝒫₁`. -/
  count_false : (Finset.univ.filter fun t : Fin (M₁ + M₂) => which t = false).card = M₁
  /-- Adaptive CPTP channel operations before query `0`, between queries, and before measurement. -/
  step : Fin (M₁ + M₂ + 1) →
    QuantumChannel (Fin ancillaDim × (Fin n → Bool)) (Fin ancillaDim × (Fin n → Bool))
  /-- Final POVM producing a classical outcome in `Ω`. -/
  meas : POVM Ω (Fin ancillaDim × (Fin n → Bool))

namespace TwoChannelAdaptiveAlgorithm

variable {n M₁ M₂ : ℕ} {Ω : Type*} [Fintype Ω]

/-- View the underlying circuit of a two-channel algorithm as a single-channel `(M₁ + M₂)`-query
`AdaptiveQuantumAlgorithm` (ignoring the schedule `which`). -/
abbrev asSingle (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) :
    AdaptiveQuantumAlgorithm n (M₁ + M₂) Ω where
  ancillaDim := alg.ancillaDim
  ancillaDim_pos := alg.ancillaDim_pos
  initState := alg.initState
  initState_isDensity := alg.initState_isDensity
  step := alg.step
  meas := alg.meas

theorem count_true (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) :
    (Finset.univ.filter fun t : Fin (M₁ + M₂) => alg.which t = true).card = M₂ := by
  let sF := Finset.univ.filter fun t : Fin (M₁ + M₂) => alg.which t = false
  let sT := Finset.univ.filter fun t : Fin (M₁ + M₂) => alg.which t = true
  have hdisj : Disjoint sF sT := Finset.disjoint_left.mpr fun t h1 h2 => by
    have hf := (Finset.mem_filter.mp h1).2
    have ht := (Finset.mem_filter.mp h2).2
    rw [hf] at ht; cases ht
  have hunion : sF ∪ sT = Finset.univ := by
    ext t
    simp only [Finset.mem_union, sF, sT, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases alg.which t <;> simp
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  have hf : sF.card = M₁ := alg.count_false
  change sT.card = M₂
  omega

/-- Joint density matrix of `alg` after `t ≤ M₁ + M₂` queries to `(𝒫₁, 𝒫₂)`. -/
noncomputable def stateAfter (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) :
    (t : ℕ) → t ≤ M₁ + M₂ →
      Matrix (Fin alg.ancillaDim × (Fin n → Bool)) (Fin alg.ancillaDim × (Fin n → Bool)) ℂ
  | 0, _ => (alg.step 0).apply alg.initState
  | t + 1, ht =>
      (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).apply
        (extendChannel (Fin alg.ancillaDim)
          (pauliChannelLin (if alg.which ⟨t, ht⟩ then P₂ else P₁))
          (alg.stateAfter P₁ P₂ t (Nat.le_of_succ_le ht)))

theorem stateAfter_zero (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) :
    alg.stateAfter P₁ P₂ 0 (Nat.zero_le _) = (alg.step 0).apply alg.initState := by
  unfold stateAfter; rfl

theorem stateAfter_succ (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) (t : ℕ) (ht : t + 1 ≤ M₁ + M₂) :
    alg.stateAfter P₁ P₂ (t + 1) ht =
      (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).apply
        (extendChannel (Fin alg.ancillaDim)
          (pauliChannelLin (if alg.which ⟨t, ht⟩ then P₂ else P₁))
          (alg.stateAfter P₁ P₂ t (Nat.le_of_succ_le ht))) := by
  rw [stateAfter]

theorem isDensityMatrix_stateAfter (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) :
    ∀ (t : ℕ) (ht : t ≤ M₁ + M₂), IsDensityMatrix (alg.stateAfter P₁ P₂ t ht)
  | 0, _ => (alg.step 0).isDensityMatrix_apply alg.initState_isDensity
  | t + 1, ht =>
      (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).isDensityMatrix_apply
        (extendChannel_pauliChannel_isDensityMatrix (Fin alg.ancillaDim) _
          (alg.isDensityMatrix_stateAfter P₁ P₂ t (Nat.le_of_succ_le ht)))

/-- Final joint density matrix of `alg` after all `M₁ + M₂` queries. -/
noncomputable def finalState (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) :
    Matrix (Fin alg.ancillaDim × (Fin n → Bool)) (Fin alg.ancillaDim × (Fin n → Bool)) ℂ :=
  alg.stateAfter P₁ P₂ (M₁ + M₂) le_rfl

theorem isDensityMatrix_finalState (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) :
    IsDensityMatrix (alg.finalState P₁ P₂) :=
  alg.isDensityMatrix_stateAfter P₁ P₂ (M₁ + M₂) le_rfl

/-- Classical output probability distribution of `alg` on Pauli channels `(P₁, P₂)`. -/
noncomputable def outputDist (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) : PMF Ω :=
  alg.meas.measureDensity (alg.finalState P₁ P₂) (alg.isDensityMatrix_finalState P₁ P₂)

theorem outputDist_apply (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) (ω : Ω) :
    alg.outputDist P₁ P₂ ω = ENNReal.ofReal (alg.meas.densityProb (alg.finalState P₁ P₂) ω) :=
  alg.meas.measureDensity_apply (alg.finalState P₁ P₂) (alg.isDensityMatrix_finalState P₁ P₂) ω

/-- Order-preserving bijection splitting the `M₁ + M₂` query indices into the `M₁` slots for `𝒫₁`
(`Sum.inl`) and the `M₂` slots for `𝒫₂` (`Sum.inr`). -/
noncomputable def whichEquiv (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) :
    Fin M₁ ⊕ Fin M₂ ≃ Fin (M₁ + M₂) :=
  let sF := Finset.univ.filter fun t : Fin (M₁ + M₂) => alg.which t = false
  let sT := Finset.univ.filter fun t : Fin (M₁ + M₂) => alg.which t = true
  let eF : Fin M₁ ≃ sF := (sF.orderIsoOfFin alg.count_false).toEquiv
  let eT : Fin M₂ ≃ sT := (sT.orderIsoOfFin alg.count_true).toEquiv
  { toFun := fun x => match x with | Sum.inl i => (eF i).1 | Sum.inr j => (eT j).1
    invFun := fun t =>
      if h : alg.which t = false then
        Sum.inl (eF.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩⟩)
      else
        Sum.inr (eT.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t,
          Bool.eq_true_of_not_eq_false h⟩⟩)
    left_inv := fun x => by
      cases x with
      | inl i =>
        have hf : alg.which (eF i).1 = false := (Finset.mem_filter.mp (eF i).2).2
        simp [hf]
      | inr j =>
        have ht : alg.which (eT j).1 = true := (Finset.mem_filter.mp (eT j).2).2
        have hnf : alg.which (eT j).1 ≠ false := by simp [ht]
        simp [hnf]
    right_inv := fun t => by
      by_cases hf : alg.which t = false
      · simp [hf]
      · simp [hf] }

theorem which_whichEquiv_inl (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) (i : Fin M₁) :
    alg.which (alg.whichEquiv (Sum.inl i)) = false := by
  unfold whichEquiv
  exact (Finset.mem_filter.mp (((Finset.univ.filter fun t => alg.which t = false).orderIsoOfFin
    alg.count_false) i).2).2

theorem which_whichEquiv_inr (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) (j : Fin M₂) :
    alg.which (alg.whichEquiv (Sum.inr j)) = true := by
  unfold whichEquiv
  exact (Finset.mem_filter.mp (((Finset.univ.filter fun t => alg.which t = true).orderIsoOfFin
    alg.count_true) j).2).2

end TwoChannelAdaptiveAlgorithm

private lemma trajStateAt_congr_two {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v w : Fin M → Fin n → Fin 4) :
    ∀ (t : ℕ) (ht : t ≤ M), (∀ j : Fin t, v ⟨j.1, lt_of_lt_of_le j.2 ht⟩ =
      w ⟨j.1, lt_of_lt_of_le j.2 ht⟩) →
      trajStateAt alg v t ht = trajStateAt alg w t ht
  | 0, _, _ => by rw [trajStateAt_zero, trajStateAt_zero]
  | t + 1, ht, hvw => by
    rw [trajStateAt_succ, trajStateAt_succ]
    have hprev := trajStateAt_congr_two alg v w t (Nat.le_of_succ_le ht) fun j =>
      hvw ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    have hlast := hvw ⟨t, Nat.lt_succ_self t⟩
    rw [hprev, hlast]

private lemma twoChannel_stateAfter_eq_sum_traj {n M₁ M₂ : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) (P₁ P₂ : PMF (Fin n → Fin 4)) :
    ∀ (t : ℕ) (ht : t ≤ M₁ + M₂),
      alg.stateAfter P₁ P₂ t ht =
        ∑ u : Fin t → Fin n → Fin 4,
          ((∏ j : Fin t, (if alg.which ⟨j.1,
            lt_of_lt_of_le j.2 ht⟩ then P₂ (u j) else P₁ (u j))).toReal : ℂ) •
            trajStateAt alg.asSingle (fun j => if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0) t ht
  | 0, ht => by
    rw [TwoChannelAdaptiveAlgorithm.stateAfter_zero]
    simp [trajStateAt_zero, Finset.univ_unique]
  | t + 1, ht => by
    have ih := twoChannel_stateAfter_eq_sum_traj alg P₁ P₂ t (Nat.le_of_succ_le ht)
    rw [TwoChannelAdaptiveAlgorithm.stateAfter_succ, ih, map_sum]
    set Pt : PMF (Fin n → Fin 4) := if alg.which ⟨t, ht⟩ then P₂ else P₁
    have hsmul : ∀ u : Fin t → Fin n → Fin 4,
        extendChannel (Fin alg.ancillaDim) (pauliChannelLin Pt)
          (((∏ j : Fin t, (if alg.which ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le ht)⟩
              then P₂ (u j) else P₁ (u j))).toReal : ℂ) •
            trajStateAt alg.asSingle
              (fun j => if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0) t (Nat.le_of_succ_le ht)) =
        ∑ a : Fin n → Fin 4,
          (((∏ j : Fin t, (if alg.which ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le ht)⟩
              then P₂ (u j) else P₁ (u j))).toReal : ℂ) * ((Pt a).toReal : ℂ)) •
            (((1 : Matrix (Fin alg.ancillaDim) (Fin alg.ancillaDim) ℂ) ⊗ₖ nPauliOp n a) *
              trajStateAt alg.asSingle
                (fun j => if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0) t (Nat.le_of_succ_le ht) *
              ((1 : Matrix (Fin alg.ancillaDim) (Fin alg.ancillaDim) ℂ) ⊗ₖ nPauliOp n a)ᴴ) := by
      intro u
      rw [map_smul, extendChannel_pauliChannel, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _
    simp_rw [hsmul]
    rw [QuantumChannel.apply_sum]
    simp_rw [QuantumChannel.apply_sum, QuantumChannel.apply_smul]
    rw [← Finset.sum_product']
    let e : (Fin t → Fin n → Fin 4) × (Fin n → Fin 4) ≃ (Fin (t + 1) → Fin n → Fin 4) :=
      { toFun := fun ⟨u, a⟩ => Fin.snoc u a
        invFun := fun w => (Fin.init w, w (Fin.last t))
        left_inv := fun ⟨u, a⟩ => by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun w => Fin.snoc_init_self w }
    refine Fintype.sum_equiv e _ _ fun ⟨u, a⟩ => ?_
    have hprod : ((∏ j : Fin t, (if alg.which ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le ht)⟩
            then P₂ (u j) else P₁ (u j))).toReal : ℂ) * ((Pt a).toReal : ℂ) =
        ((∏ j : Fin (t + 1), (if alg.which ⟨j.1, lt_of_lt_of_le j.2 ht⟩
            then P₂ (e (u, a) j) else P₁ (e (u, a) j))).toReal : ℂ) := by
      rw [← Complex.ofReal_mul, ← ENNReal.toReal_mul]
      congr 2
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [e, Fin.snoc_castSucc]
      · simp only [Pt, e, Equiv.coe_fn_mk, Fin.snoc_last]
        cases h : alg.which ⟨t, ht⟩ <;> simp [Fin.last, h]
    rw [hprod]
    congr 1
    symm
    rw [trajStateAt_succ]
    have ha : (if h : t < t + 1 then e (u, a) ⟨t, h⟩ else fun _ => 0) = a := by simp [e, Fin.snoc]
    rw [ha]
    have hprev :
        trajStateAt alg.asSingle
            (fun j => if h : j.1 < t + 1 then e (u, a) ⟨j.1, h⟩ else fun _ => 0) t
            (Nat.le_of_succ_le ht) =
          trajStateAt alg.asSingle
            (fun j => if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0) t
            (Nat.le_of_succ_le ht) := by
      refine trajStateAt_congr_two alg.asSingle _ _ t (Nat.le_of_succ_le ht) fun j => ?_
      have hj1 : j.1 < t := j.2
      have hj2 : j.1 < t + 1 := Nat.lt_succ_of_lt j.2
      simp only [hj1, hj2, ↓reduceDIte, e, Equiv.coe_fn_mk, Fin.snoc, cast_eq]
      rfl
    rw [hprev]

/-- Channel-independent classical randomized post-processing kernel associated to any two-channel
adaptive quantum algorithm `alg`. -/
noncomputable def twoChannelClassicalPostProcess {n M₁ M₂ : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω)
    (xy : (Fin M₁ → Fin n → Fin 4) × (Fin M₂ → Fin n → Fin 4)) : PMF Ω :=
  classicalPostProcess alg.asSingle fun t => Sum.elim xy.1 xy.2 (alg.whichEquiv.symm t)

/-- **Two-channel Bell bisimulation (`main.tex:665-674`)**:
Running any adaptive quantum algorithm making `M₁` queries to `𝒫₁` and `M₂` queries to `𝒫₂` yields
the exact same output distribution as drawing `M₁` i.i.d. samples from `P₁`, `M₂` independent i.i.d.
samples from `P₂`, and applying the channel-independent classical kernel
`twoChannelClassicalPostProcess alg`. -/
theorem twoChannel_outputDist_eq_iid_bind {n M₁ M₂ : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) (P₁ P₂ : PMF (Fin n → Fin 4)) :
    alg.outputDist P₁ P₂ =
      ((iid P₁ M₁).bind fun x => (iid P₂ M₂).map fun y => (x, y)).bind
        (twoChannelClassicalPostProcess alg) := by
  let eTraj : ((Fin M₁ → Fin n → Fin 4) × (Fin M₂ → Fin n → Fin 4)) ≃
      (Fin (M₁ + M₂) → Fin n → Fin 4) :=
    { toFun := fun xy t => Sum.elim xy.1 xy.2 (alg.whichEquiv.symm t)
      invFun := fun v => (fun i => v (alg.whichEquiv (Sum.inl i)),
        fun j => v (alg.whichEquiv (Sum.inr j)))
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun v => by
        ext t k
        dsimp only
        cases h : alg.whichEquiv.symm t with
        | inl i =>
          have ht : alg.whichEquiv (Sum.inl i) = t := by rw [← h, Equiv.apply_symm_apply]
          simp [ht]
        | inr j =>
          have ht : alg.whichEquiv (Sum.inr j) = t := by rw [← h, Equiv.apply_symm_apply]
          simp [ht] }
  have hfin : alg.finalState P₁ P₂ =
      ∑ v : Fin (M₁ + M₂) → Fin n → Fin 4,
        ((∏ t : Fin (M₁ + M₂), (if alg.which t then P₂ (v t) else P₁ (v t))).toReal : ℂ) •
          trajState alg.asSingle v := by
    change alg.stateAfter P₁ P₂ (M₁ + M₂) le_rfl = _
    rw [twoChannel_stateAfter_eq_sum_traj]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    rw [trajState_eq]
    exact trajStateAt_congr_two alg.asSingle _ _ (M₁ + M₂) le_rfl fun j => by simp [j.2]
  have hprod_eq : ∀ xy : (Fin M₁ → Fin n → Fin 4) × (Fin M₂ → Fin n → Fin 4),
      (∏ t : Fin (M₁ + M₂),
        (if alg.which t then P₂ (eTraj xy t) else P₁ (eTraj xy t))) =
      iid P₁ M₁ xy.1 * iid P₂ M₂ xy.2 := fun ⟨x, y⟩ => by
    rw [Fintype.prod_equiv alg.whichEquiv.symm _ (fun s =>
      if alg.which (alg.whichEquiv s) then P₂ (Sum.elim x y s) else P₁ (Sum.elim x y s))
      (fun t => by simp [eTraj])]
    rw [Fintype.prod_sum_type, iid_apply, iid_apply]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [alg.which_whichEquiv_inl i]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [alg.which_whichEquiv_inr j]
  have hpair_apply : ∀ xy : (Fin M₁ → Fin n → Fin 4) × (Fin M₂ → Fin n → Fin 4),
      ((iid P₁ M₁).bind fun x => (iid P₂ M₂).map fun y => (x, y)) xy =
        iid P₁ M₁ xy.1 * iid P₂ M₂ xy.2 := fun ⟨x, y⟩ => by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
    · congr 1
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [show (x, y) ≠ (x, y') from fun h => hy' (congrArg Prod.snd h).symm]
      · simp
    · intro x' _ hx'
      have h0 : (PMF.map (fun y' => (x', y')) (iid P₂ M₂)) (x, y) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun y' _ => by
          simp [show (x, y) ≠ (x', y') from fun h => hx' (congrArg Prod.fst h).symm]
      rw [h0, mul_zero]
    · simp
  ext ω
  rw [alg.outputDist_apply, hfin, POVM.densityProb, Matrix.mul_sum, Matrix.trace_sum]
  have hre : (∑ v : Fin (M₁ + M₂) → Fin n → Fin 4,
      (alg.meas.effect ω *
        (((∏ t : Fin (M₁ + M₂), (if alg.which t then P₂ (v t) else P₁ (v t))).toReal : ℂ) •
          trajState alg.asSingle v)).trace).re =
      ∑ xy : (Fin M₁ → Fin n → Fin 4) × (Fin M₂ → Fin n → Fin 4),
        (iid P₁ M₁ xy.1 * iid P₂ M₂ xy.2).toReal *
          alg.asSingle.meas.densityProb (trajState alg.asSingle (eTraj xy)) ω := by
    rw [Complex.re_sum]
    symm
    refine Fintype.sum_equiv eTraj _ _ fun xy => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hprod_eq xy]
    rfl
  rw [hre, PMF.bind_apply, tsum_fintype]
  have hnn : ∀ xy : (Fin M₁ → Fin n → Fin 4) × (Fin M₂ → Fin n → Fin 4),
      0 ≤ (iid P₁ M₁ xy.1 * iid P₂ M₂ xy.2).toReal *
        alg.asSingle.meas.densityProb (trajState alg.asSingle (eTraj xy)) ω := fun xy =>
    mul_nonneg ENNReal.toReal_nonneg
      (alg.asSingle.meas.densityProb_nonneg (isDensityMatrix_trajState alg.asSingle _).posSemidef ω)
  rw [ENNReal.ofReal_sum_of_nonneg fun xy _ => hnn xy]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [hpair_apply xy, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ((iid P₁ M₁).apply_ne_top _)
      ((iid P₂ M₂).apply_ne_top _))]
  dsimp only [twoChannelClassicalPostProcess]
  rw [classicalPostProcess_apply]
  rfl

/-- Explicit non-adaptive two-channel Bell-measurement algorithm making `M₁` Bell queries to `𝒫₁`
followed by `M₂` Bell queries to `𝒫₂`, then applying classical post-processing `T`. -/
noncomputable def nonAdaptiveTwoChannelBellAlgorithm (n M₁ M₂ : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M₁ → Fin n → Fin 4) → (Fin M₂ → Fin n → Fin 4) → PMF Ω) :
    TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω :=
  let alg₀ := nonAdaptiveBellAlgorithm n (M₁ + M₂) fun v =>
    T (fun i => v ⟨i.1, by omega⟩) (fun j => v ⟨M₁ + j.1, by omega⟩)
  { ancillaDim := alg₀.ancillaDim
    ancillaDim_pos := alg₀.ancillaDim_pos
    initState := alg₀.initState
    initState_isDensity := alg₀.initState_isDensity
    which := fun t => decide (M₁ ≤ t.1)
    count_false := by
      have hsub : (Finset.univ.filter fun t : Fin (M₁ + M₂) => decide (M₁ ≤ t.1) = false) =
          Finset.univ.image (fun i : Fin M₁ => (⟨i.1, by omega⟩ : Fin (M₁ + M₂))) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_le,
          Finset.mem_image]
        exact ⟨fun h => ⟨⟨t.1, h⟩, rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.2⟩
      have hinj : Function.Injective (fun i : Fin M₁ => (⟨i.1, by omega⟩ : Fin (M₁ + M₂))) :=
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      rw [hsub, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    step := alg₀.step
    meas := alg₀.meas }

private lemma strictMono_fin_eq_val {m : ℕ} (φ : Fin m → ℕ) (hmono : StrictMono φ)
    (hlt : ∀ i : Fin m, φ i < m) : ∀ i : Fin m, φ i = i.1 := by
  have hge : ∀ (k : ℕ) (hk : k < m), k ≤ φ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : φ ⟨k, Nat.lt_of_succ_lt hk⟩ < φ ⟨k + 1, hk⟩ :=
        hmono (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      omega
  have hle : ∀ (d : ℕ) (k : ℕ) (hk : k < m), m - 1 - k = d → φ ⟨k, hk⟩ ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hlt' := hlt ⟨k, hk⟩
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < m := by omega
      have h1 := ih (k + 1) hk1 (by omega)
      have h2 : φ ⟨k, hk⟩ < φ ⟨k + 1, hk1⟩ :=
        hmono (show (⟨k, hk⟩ : Fin m) < ⟨k + 1, hk1⟩ from Nat.lt_succ_self k)
      omega
  intro ⟨k, hk⟩
  exact le_antisymm (hle (m - 1 - k) k hk rfl) (hge k hk)

/-- The non-adaptive two-channel Bell-measurement algorithm realizes any paired classical
post-processor `T` identically on every pair of Pauli channels `(P₁, P₂)`. -/
theorem nonAdaptiveTwoChannelBellAlgorithm_outputDist (n M₁ M₂ : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M₁ → Fin n → Fin 4) → (Fin M₂ → Fin n → Fin 4) → PMF Ω)
    (P₁ P₂ : PMF (Fin n → Fin 4)) :
    (nonAdaptiveTwoChannelBellAlgorithm n M₁ M₂ T).outputDist P₁ P₂ =
      ((iid P₁ M₁).bind fun x => (iid P₂ M₂).map fun y => (x, y)).bind fun xy => T xy.1 xy.2 := by
  let alg := nonAdaptiveTwoChannelBellAlgorithm n M₁ M₂ T
  change alg.outputDist P₁ P₂ = _
  rw [twoChannel_outputDist_eq_iid_bind alg P₁ P₂]
  congr 1
  funext ⟨x, y⟩
  unfold twoChannelClassicalPostProcess
  have hasSingle : alg.asSingle = nonAdaptiveBellAlgorithm n (M₁ + M₂) (fun v =>
      T (fun i => v ⟨i.1, by omega⟩) (fun j => v ⟨M₁ + j.1, by omega⟩)) := rfl
  rw [hasSingle, classicalPostProcess_nonAdaptiveBellAlgorithm]
  have hlt : ∀ i : Fin M₁, alg.whichEquiv (Sum.inl i) = ⟨i.1, by omega⟩ := by
    let φ : Fin M₁ → ℕ := fun i => (alg.whichEquiv (Sum.inl i)).1
    have hmono : StrictMono φ := fun a b hab => by
      dsimp only [φ, TwoChannelAdaptiveAlgorithm.whichEquiv]
      exact (Finset.orderIsoOfFin _ alg.count_false).strictMono hab
    have hbd : ∀ i : Fin M₁, φ i < M₁ := fun i => by
      have hf := alg.which_whichEquiv_inl i
      dsimp only [alg, nonAdaptiveTwoChannelBellAlgorithm] at hf
      simp only [decide_eq_false_iff_not, not_le] at hf
      exact hf
    intro i
    exact Fin.ext (strictMono_fin_eq_val φ hmono hbd i)
  have hge : ∀ j : Fin M₂, alg.whichEquiv (Sum.inr j) = ⟨M₁ + j.1, by omega⟩ := by
    have hlo : ∀ j : Fin M₂, M₁ ≤ (alg.whichEquiv (Sum.inr j)).1 := fun j => by
      have ht := alg.which_whichEquiv_inr j
      dsimp only [alg, nonAdaptiveTwoChannelBellAlgorithm] at ht
      simp only [decide_eq_true_eq] at ht
      exact ht
    let ψ : Fin M₂ → ℕ := fun j => (alg.whichEquiv (Sum.inr j)).1 - M₁
    have hmono : StrictMono ψ := fun a b hab => by
      have hlt' : (alg.whichEquiv (Sum.inr a)).1 < (alg.whichEquiv (Sum.inr b)).1 := by
        dsimp only [TwoChannelAdaptiveAlgorithm.whichEquiv]
        exact (Finset.orderIsoOfFin _ alg.count_true).strictMono hab
      have ha := hlo a
      dsimp only [ψ]
      omega
    have hbd : ∀ j : Fin M₂, ψ j < M₂ := fun j => by
      have hj := (alg.whichEquiv (Sum.inr j)).2
      have h1 := hlo j
      dsimp only [ψ]
      omega
    intro j
    have heq := strictMono_fin_eq_val ψ hmono hbd j
    have h1 := hlo j
    dsimp only [ψ] at heq
    exact Fin.ext (by dsimp only; omega)
  congr 1
  · ext i k
    dsimp only
    rw [← hlt i, Equiv.symm_apply_apply]; rfl
  · ext j k
    dsimp only
    rw [← hge j, Equiv.symm_apply_apply]; rfl

/-- **Two-channel non-adaptivity (`main.tex:665-674`)**:
For every two-channel adaptive quantum algorithm `alg` making `M₁` queries to `𝒫₁` and `M₂` queries
to `𝒫₂`, there is a non-adaptive two-channel Bell algorithm with the exact same output distribution
on every pair `(P₁, P₂)`. -/
theorem twoChannel_adaptivity_not_helpful {n M₁ M₂ : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) :
    ∃ T : (Fin M₁ → Fin n → Fin 4) → (Fin M₂ → Fin n → Fin 4) → PMF Ω,
      ∀ P₁ P₂ : PMF (Fin n → Fin 4),
        (nonAdaptiveTwoChannelBellAlgorithm n M₁ M₂ T).outputDist P₁ P₂ = alg.outputDist P₁ P₂ :=
  ⟨fun x y => twoChannelClassicalPostProcess alg (x, y), fun P₁ P₂ => by
    rw [nonAdaptiveTwoChannelBellAlgorithm_outputDist, twoChannel_outputDist_eq_iid_bind]⟩

/-- Specification of an adaptive quantum Pauli channel diamond-distance estimator using `M₁` queries
to `𝒫₁` and `M₂` queries to `𝒫₂` (`main.tex:249-252, 667-674`). -/
def IsPauliDiamondEstimator {n M₁ M₂ : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) (decode : Ω → ℝ) (ε δ : ℝ) : Prop :=
  ∀ P₁ P₂ : PMF (Fin n → Fin 4),
    ((alg.outputDist P₁ P₂).toOuterMeasure
      {ω | ε ≤ |decode ω - diamondDist (pauliChannelLin P₁) (pauliChannelLin P₂)|}).toReal ≤ δ

theorem isPauliDiamondEstimator_iff {n M₁ M₂ : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : TwoChannelAdaptiveAlgorithm n M₁ M₂ Ω) (decode : Ω → ℝ) (ε δ : ℝ) :
    IsPauliDiamondEstimator alg decode ε δ ↔
      ∀ P₁ P₂ : PMF (Fin n → Fin 4),
        ((alg.outputDist P₁ P₂).toOuterMeasure
          {ω | ε ≤ |decode ω - diamondDist (pauliChannelLin P₁) (pauliChannelLin P₂)|}).toReal ≤
          δ := by
  unfold IsPauliDiamondEstimator; rfl

/-! ### Part 3: Corollaries 4 & 6 (`main.tex:249-252, 667-674`) -/

private lemma half_le_log_two_dm : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
  rw [one_div, Real.log_inv] at h
  linarith only [h]

private lemma log_two_le_one_dm : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma log_four_bounds : (1 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 2 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
  rw [h4]
  exact ⟨by linarith only [half_le_log_two_dm], by linarith only [log_two_le_one_dm]⟩

private lemma iid_map_equiv {α β : Type*} [Finite α] [Finite β] {N : ℕ}
    (e : α ≃ β) (P : PMF α) :
    (iid P N).map (fun x : Fin N → α => fun i : Fin N => e (x i)) = iid (P.map e) N := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  ext y
  rw [PMF.map_apply, tsum_fintype, iid_apply]
  let x₀ : Fin N → α := fun i => e.symm (y i)
  rw [Finset.sum_eq_single x₀]
  · simp only [x₀, Equiv.apply_symm_apply, ↓reduceIte, iid_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm (y i))]
    · simp
    · intro a _ ha; simp [show y i ≠ e a from fun h => ha (e.injective (by simp [h]))]
    · simp
  · intro x _ hx
    have hne : y ≠ fun i => e (x i) := fun h => hx (by ext i; dsimp only [x₀]; rw [h]; simp)
    simp [hne]
  · simp

private lemma iid_prefix_map {α : Type*} [Finite α] {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (P : PMF α) :
    (iid P N₂).map (fun x : Fin N₂ → α => fun i : Fin N₁ => x (Fin.castLE h i)) = iid P N₁ := by
  classical
  have := Fintype.ofFinite α
  ext u
  rw [PMF.map_apply, tsum_fintype]
  let eSplit : (Fin N₂ → α) ≃ (Fin N₁ → α) × (Fin (N₂ - N₁) → α) :=
    { toFun := fun x => (fun i => x (Fin.castLE h i), fun j => x ⟨N₁ + j.1, by omega⟩)
      invFun := fun pq t => if ht : t.1 < N₁ then pq.1 ⟨t.1, ht⟩ else pq.2 ⟨t.1 - N₁, by omega⟩
      left_inv := fun x => by
        ext t
        by_cases ht : t.1 < N₁
        · simp [ht, Fin.castLE]
        · simp only [ht, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨p, q⟩ => by
        ext i
        · simp [Fin.castLE, i.2]
        · have hnot : ¬ (N₁ + i.1 < N₁) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega }
  have hprod : ∀ x : Fin N₂ → α,
      iid P N₂ x = iid P N₁ (eSplit x).1 * iid P (N₂ - N₁) (eSplit x).2 := fun x => by
    rw [iid_apply, iid_apply, iid_apply]
    let eFin : Fin N₁ ⊕ Fin (N₂ - N₁) ≃ Fin N₂ :=
      { toFun := Sum.elim (Fin.castLE h) (fun j => ⟨N₁ + j.1, by omega⟩)
        invFun := fun t => if ht : t.1 < N₁ then Sum.inl ⟨t.1, ht⟩ else Sum.inr ⟨t.1 - N₁, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i => simp [Fin.castLE, i.2]
          | inr j =>
            have hnot : ¬ (N₁ + j.1 < N₁) := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega
        right_inv := fun t => by
          by_cases ht : t.1 < N₁
          · simp [ht, Fin.castLE]
          · simp only [ht, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
    rw [← Fintype.prod_equiv eFin (fun s => P (x (eFin s))) (fun t => P (x t)) (fun _ => rfl),
      Fintype.prod_sum_type]
    rfl
  rw [Fintype.sum_equiv eSplit _ (fun pq => if u =
    pq.1 then iid P N₁ pq.1 * iid P (N₂ - N₁) pq.2 else 0)
    (fun x => by rw [hprod x]; split_ifs <;> first | rfl | contradiction)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hsum : ∑ q : Fin (N₂ - N₁) → α, iid P (N₂ - N₁) q = 1 := by
      simpa [tsum_fintype] using (iid P (N₂ - N₁)).tsum_coe
    rw [hsum, mul_one]
  · intro p _ hp
    exact Finset.sum_eq_zero fun q _ => by simp [hp.symm]
  · simp

private lemma lpDist_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P₁ P₂ : PMF α) :
    lpDist 1 (P₁.map e) (P₂.map e) = lpDist 1 P₁ P₂ := by
  rw [lpDist_one_eq, lpDist_one_eq]
  symm
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have hmap : ∀ P : PMF α, P.map e (e a) = P a := fun P => by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [show e a ≠ e a' from fun h => ha' (e.injective h.symm)]
    · simp
  rw [hmap P₁, hmap P₂]

private lemma toOuterMeasure_pair_map {α β γ δ : Type*}
    (μ₁ : PMF α) (μ₂ : PMF β) (f : α → γ) (g : β → δ) (S : Set (γ × δ)) :
    ((μ₁.map f).bind fun x => (μ₂.map g).map fun y => (x, y)).toOuterMeasure S =
      (μ₁.bind fun x => μ₂.map fun y => (x, y)).toOuterMeasure {xy | (f xy.1, g xy.2) ∈ S} := by
  have heq : ((μ₁.map f).bind fun x => (μ₂.map g).map fun y => (x, y)) =
      (μ₁.bind fun x => μ₂.map fun y => (x, y)).map fun xy => (f xy.1, g xy.2) := by
    rw [PMF.bind_map, PMF.map_bind]
    congr 1; funext x
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [heq, PMF.toOuterMeasure_map_apply]; rfl

/-- **Corollaries 4 & 6 — Upper bound (`main.tex:249-252, 667-671`)**:
For sufficiently large `n`, there exist positive constants `α, γ` such that for every `ε ∈ (0, 1)`,
a non-adaptive two-channel Bell-measurement algorithm using `⌈(γ / ε²) * (4^n / n)⌉` queries to
each of `𝒫₁` and `𝒫₂` estimates `‖𝒫₁ - 𝒫₂‖_⋄` (`= ℓ₁(P₁, P₂)`) to within `< ε` with failure
probability at most `exp (-4 ^ (n * α))`. -/
theorem corollary4_6_pauli_diamond_upper :
    ∃ (n₀ : ℕ) (α γ : ℝ), 0 < α ∧ 0 < γ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 →
        let N : ℕ := Nat.ceil ((γ / ε ^ 2) * ((4 : ℝ) ^ n / (n : ℝ)))
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : TwoChannelAdaptiveAlgorithm n N N Ω) (decode : Ω → ℝ),
          IsPauliDiamondEstimator alg decode ε (Real.exp (-(4 : ℝ) ^ ((n : ℝ) * α))) := by
  obtain ⟨k₀, α, γ, hα, hγ, hupper⟩ := lemma7_l1_upper
  let n₀ : ℕ := max 2 k₀
  refine ⟨n₀, α, γ, hα, hγ, ?_⟩
  intro n hn ε hε0 hε1 N
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let k : ℕ := 4 ^ n
  have hk_ge : k₀ ≤ k := by
    have hk₀_le_n : k₀ ≤ n := le_trans (le_max_right _ _) hn
    have hn_le_4n : n ≤ 4 ^ n := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by norm_num) n)
    exact le_trans hk₀_le_n hn_le_4n
  have hlog_ge_n : (n : ℝ) ≤ Real.log (k : ℝ) := by
    dsimp only [k]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := mul_le_mul_of_nonneg_left log_four_bounds.1 hn_pos.le
    linarith only [this]
  let N₁ : ℕ := Nat.ceil ((γ / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
  have hN₁_le_N : N₁ ≤ N := by
    refine Nat.ceil_mono ?_
    have hk_eq : (k : ℝ) = (4 : ℝ) ^ n := by dsimp only [k]; rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [← hk_eq]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hn_pos hlog_ge_n) (by positivity)
  have hcard : Fintype.card (Fin n → Fin 4) = k := by simp [k]
  let e : (Fin n → Fin 4) ≃ Fin k := Fintype.equivFinOfCardEq hcard
  let E : (Fin N → Fin n → Fin 4) → (Fin N → Fin n → Fin 4) → ℝ := fun x y =>
    l1DistanceEstimator k N₁ (fun i : Fin N₁ => e (x (Fin.castLE hN₁_le_N i)))
      (fun i : Fin N₁ => e (y (Fin.castLE hN₁_le_N i)))
  let Ω : Type := (Fin N → Fin n → Fin 4) × (Fin N → Fin n → Fin 4)
  let alg : TwoChannelAdaptiveAlgorithm n N N Ω :=
    nonAdaptiveTwoChannelBellAlgorithm n N N fun x y => PMF.pure (x, y)
  refine ⟨Ω, inferInstance, alg, fun xy => E xy.1 xy.2, ?_⟩
  rw [isPauliDiamondEstimator_iff]
  intro P₁ P₂
  have hout : alg.outputDist P₁ P₂ = (iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y) := by
    dsimp only [alg]
    rw [nonAdaptiveTwoChannelBellAlgorithm_outputDist, PMF.bind_pure]
  rw [hout, diamondDist_pauliChannel]
  have hE1 := hupper k hk_ge ε hε0 hε1
  rw [isL1DistanceEstimator_iff] at hE1
  have hspec := hE1 (P₁.map e) (P₂.map e)
  rw [lpDist_map_equiv e P₁ P₂] at hspec
  have hred : ((iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y)).toOuterMeasure
        {xy | ε ≤ |E xy.1 xy.2 - lpDist 1 P₁ P₂|} =
      ((iid (P₁.map e) N₁).bind fun x => (iid (P₂.map e) N₁).map fun y => (x, y)).toOuterMeasure
        {xy | ε ≤ |l1DistanceEstimator k N₁ xy.1 xy.2 - lpDist 1 P₁ P₂|} := by
    have hm : ∀ P : PMF (Fin n → Fin 4),
        (iid P N).map (fun x : Fin N → Fin n → Fin 4 =>
          fun i : Fin N₁ => e (x (Fin.castLE hN₁_le_N i))) = iid (P.map e) N₁ := fun P => by
      have hcomp : (fun x : Fin N → Fin n → Fin 4 =>
          fun i : Fin N₁ => e (x (Fin.castLE hN₁_le_N i))) =
          (fun u : Fin N₁ → Fin n → Fin 4 => fun i => e (u i)) ∘
            (fun x : Fin N → Fin n → Fin 4 => fun i => x (Fin.castLE hN₁_le_N i)) := rfl
      rw [hcomp, ← PMF.map_comp, iid_prefix_map hN₁_le_N P, iid_map_equiv e P]
    rw [← hm P₁, ← hm P₂, toOuterMeasure_pair_map]
    rfl
  rw [hred]
  have hexp_eq : (k : ℝ) ^ α = (4 : ℝ) ^ ((n : ℝ) * α) := by
    dsimp only [k]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (4 : ℝ) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [← hexp_eq]
  exact hspec

/-- **Corollaries 4 & 6 — Adaptive quantum lower bound (`main.tex:249-252, 672`)**:
For sufficiently large `n` and all `0 < ε ≤ ε₀`, any two-channel adaptive quantum algorithm using
`N` queries to each of `𝒫₁` and `𝒫₂` that estimates `‖𝒫₁ - 𝒫₂‖_⋄` to within `< ε` with failure
probability at most `1/16` requires `Ω(4^n / (n ε²))` queries. -/
theorem corollary4_6_pauli_diamond_lower :
    ∃ (n₀ : ℕ) (c ε₀ : ℝ), 0 < c ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ N : ℕ,
        (∃ (Ω : Type) (_ : Fintype Ω) (alg : TwoChannelAdaptiveAlgorithm n N N Ω)
          (decode : Ω → ℝ), IsPauliDiamondEstimator alg decode ε (1 / 16)) →
        c * ((4 : ℝ) ^ n / ((n : ℝ) * ε ^ 2)) ≤ (N : ℝ) := by
  obtain ⟨k₀, c, ε₀, hc, hε₀, hlower⟩ := lemma7_l1_lower
  let n₀ : ℕ := max 2 k₀
  refine ⟨n₀, c / 2, ε₀, by positivity, hε₀, ?_⟩
  intro n hn ε hε0 hε_hi N ⟨Ω, _, alg, decode, hest⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let k : ℕ := 4 ^ n
  have hk_ge : k₀ ≤ k := by
    have hk₀_le_n : k₀ ≤ n := le_trans (le_max_right _ _) hn
    have hn_le_4n : n ≤ 4 ^ n := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by norm_num) n)
    exact le_trans hk₀_le_n hn_le_4n
  have hΩ_ne : Nonempty Ω := by
    have hP := (alg.outputDist (uniformOfFintype (Fin n → Fin 4))
      (uniformOfFintype (Fin n → Fin 4))).support_nonempty
    obtain ⟨ω, _⟩ := hP
    exact ⟨ω⟩
  obtain ⟨Ed, hEd⟩ := derandomize_real_estimator
    (β := (Fin N → Fin n → Fin 4) × (Fin N → Fin n → Fin 4))
    (twoChannelClassicalPostProcess alg) decode
  have hcard : Fintype.card (Fin n → Fin 4) = k := by simp [k]
  let e : (Fin n → Fin 4) ≃ Fin k := Fintype.equivFinOfCardEq hcard
  let E : (Fin N → Fin k) → (Fin N → Fin k) → ℝ := fun x y =>
    Ed (fun i => e.symm (x i), fun i => e.symm (y i))
  have hdet : IsL1DistanceEstimator E ε (1 / 8) := by
    rw [isL1DistanceEstimator_iff]
    intro Q₁ Q₂
    let P₁ : PMF (Fin n → Fin 4) := Q₁.map e.symm
    let P₂ : PMF (Fin n → Fin 4) := Q₂.map e.symm
    have hlp : lpDist 1 Q₁ Q₂ = lpDist 1 P₁ P₂ := by
      have h1 := lpDist_map_equiv e.symm Q₁ Q₂
      exact h1.symm
    have hm : ∀ Q : PMF (Fin k),
        (iid Q N).map (fun x : Fin N → Fin k => fun i : Fin N => e.symm (x i)) =
          iid (Q.map e.symm) N := fun Q => iid_map_equiv e.symm Q
    have hpull : ((iid Q₁ N).bind fun x => (iid Q₂ N).map fun y => (x, y)).toOuterMeasure
          {xy | ε ≤ |E xy.1 xy.2 - lpDist 1 Q₁ Q₂|} =
        ((iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y)).toOuterMeasure
          {xy | ε ≤ |Ed xy - lpDist 1 P₁ P₂|} := by
      rw [hlp, ← hm Q₁, ← hm Q₂, toOuterMeasure_pair_map]; rfl
    rw [hpull]
    have hder := hEd ((iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y))
      (lpDist 1 P₁ P₂) ε
    rw [isPauliDiamondEstimator_iff] at hest
    have hq := hest P₁ P₂
    rw [twoChannel_outputDist_eq_iid_bind, diamondDist_pauliChannel] at hq
    linarith only [hder, hq]
  have hlb := hlower k hk_ge ε hε0 hε_hi N ⟨E, hdet⟩
  have hlog_le : Real.log (k : ℝ) ≤ 2 * (n : ℝ) := by
    dsimp only [k]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := mul_le_mul_of_nonneg_left log_four_bounds.2 hn_pos.le
    linarith only [this]
  have hlog_pos : 0 < Real.log (k : ℝ) := by
    dsimp only [k]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := mul_le_mul_of_nonneg_left log_four_bounds.1 hn_pos.le
    linarith only [this, hn_pos]
  calc (c / 2) * ((4 : ℝ) ^ n / ((n : ℝ) * ε ^ 2))
      = c * ((k : ℝ) / (ε ^ 2 * (2 * (n : ℝ)))) := by
          dsimp only [k]; rw [Nat.cast_pow, Nat.cast_ofNat]; ring
    _ ≤ c * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg ε))) hc.le
    _ ≤ (N : ℝ) := hlb

/-- **Corollaries 4 & 6 (`corollary estimate diamond` / `Cor estimate diamond formally`,
`main.tex:249-252, 667-674`)**:
Estimating the diamond distance `‖𝒫₁ - 𝒫₂‖_⋄ = ℓ₁(P₁, P₂)` between two `n`-qubit Pauli channels has
optimal adaptive quantum query complexity `Θ(4^n / (n ε²))`, achieved non-adaptively via Bell
measurements. -/
theorem corollary4_6_pauli_diamond_estimation :
    (∃ (n₀ : ℕ) (α γ : ℝ), 0 < α ∧ 0 < γ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 →
        let N : ℕ := Nat.ceil ((γ / ε ^ 2) * ((4 : ℝ) ^ n / (n : ℝ)))
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : TwoChannelAdaptiveAlgorithm n N N Ω) (decode : Ω → ℝ),
          IsPauliDiamondEstimator alg decode ε (Real.exp (-(4 : ℝ) ^ ((n : ℝ) * α)))) ∧
    (∃ (n₀ : ℕ) (c ε₀ : ℝ), 0 < c ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ N : ℕ,
        (∃ (Ω : Type) (_ : Fintype Ω) (alg : TwoChannelAdaptiveAlgorithm n N N Ω)
          (decode : Ω → ℝ), IsPauliDiamondEstimator alg decode ε (1 / 16)) →
        c * ((4 : ℝ) ^ n / ((n : ℝ) * ε ^ 2)) ≤ (N : ℝ)) :=
  ⟨corollary4_6_pauli_diamond_upper, corollary4_6_pauli_diamond_lower⟩

/-! ### Part 4: Public unconditional joint non-vacuity witnesses -/

private noncomputable def twoQubitBiasedPMF (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    PMF (Fin 2 → Fin 4) :=
  let i₀ : Fin 2 → Fin 4 := fun _ => 0
  let i₁ : Fin 2 → Fin 4 := fun _ => 1
  have hne : i₀ ≠ i₁ := fun h => by
    have := congrFun h 0; simp [i₀, i₁] at this
  PMF.ofFintype (fun i =>
      if i = i₀ then ENNReal.ofReal w
      else if i = i₁ then ENNReal.ofReal (1 - w) else 0) (by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        (if i = i₀ then ENNReal.ofReal w else if i = i₁ then ENNReal.ofReal (1 - w) else 0) =
        ∑ i ∈ Finset.univ.erase i₀, if i = i₁ then ENNReal.ofReal (1 - w) else 0 :=
      Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest, Finset.sum_ite_eq']
    simp only [Finset.mem_erase, ne_eq, hne.symm, not_false_eq_true, Finset.mem_univ,
      and_self, ↓reduceIte]
    rw [← ENNReal.ofReal_add hw0 (sub_nonneg.mpr hw1), add_sub_cancel, ENNReal.ofReal_one])

/-- **Concrete `2`-qubit non-degenerate witness for Magesan–Gambetta–Emerson**:
There exist two distinct non-uniform `2`-qubit Pauli channels `P₁, P₂` (`4^2 = 16` Pauli operators)
whose diamond distance equals `1` and such that `P₁` is strictly bounded away from white noise. -/
theorem pauli_diamond_concrete_witness :
    ∃ P₁ P₂ : PMF (Fin 2 → Fin 4),
      diamondDist (pauliChannelLin P₁) (pauliChannelLin P₂) = 1 ∧
      0 < lpDist 1 P₁ (uniformOfFintype (Fin 2 → Fin 4)) ∧
      supportSize P₁ = 2 := by
  let i₀ : Fin 2 → Fin 4 := fun _ => 0
  let i₁ : Fin 2 → Fin 4 := fun _ => 1
  have hne : i₀ ≠ i₁ := fun h => by have := congrFun h 0; simp [i₀, i₁] at this
  let P₁ := twoQubitBiasedPMF (3 / 4) (by norm_num) (by norm_num)
  let P₂ := twoQubitBiasedPMF (1 / 4) (by norm_num) (by norm_num)
  have hP₁_0 : (P₁ i₀).toReal = 3 / 4 := by
    simp [P₁, twoQubitBiasedPMF, i₀]; norm_num
  have hP₁_1 : (P₁ i₁).toReal = 1 / 4 := by
    simp [P₁, twoQubitBiasedPMF, i₀, i₁, hne.symm]; norm_num
  have hP₂_0 : (P₂ i₀).toReal = 1 / 4 := by
    simp [P₂, twoQubitBiasedPMF, i₀]
  have hP₂_1 : (P₂ i₁).toReal = 3 / 4 := by
    simp [P₂, twoQubitBiasedPMF, i₀, i₁, hne.symm]; norm_num
  have hother : ∀ i : Fin 2 → Fin 4, i ≠ i₀ → i ≠ i₁ → (P₁ i).toReal = 0 ∧ (P₂ i).toReal = 0 :=
    fun i h0 h1 => by simp [P₁, P₂, twoQubitBiasedPMF, i₀, i₁, h0, h1]
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · rw [diamondDist_pauliChannel, lpDist_one_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
    have hzero : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, |(P₁ i).toReal - (P₂ i).toReal| = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have h0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [(hother i h0 h1).1, (hother i h0 h1).2, sub_self, abs_zero]
    rw [hzero, add_zero, hP₁_0, hP₂_0, hP₁_1, hP₂_1]
    norm_num
  · rw [lpDist_one_eq]
    have hterm : 0 < |(P₁ i₀).toReal - (uniformOfFintype (Fin 2 → Fin 4) i₀).toReal| := by
      have hu : (uniformOfFintype (Fin 2 → Fin 4) i₀).toReal = 1 / 16 := by
        simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      rw [hP₁_0, hu]; norm_num
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun i =>
        |(P₁ i).toReal - (uniformOfFintype (Fin 2 → Fin 4) i).toReal|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i₀))
  · classical
    rw [supportSize_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin 2 → Fin 4 => P₁ i ≠ 0) = {i₀, i₁} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hnz
        by_contra hnot
        push Not at hnot
        apply hnz
        simp [P₁, twoQubitBiasedPMF, i₀, i₁, hnot.1, hnot.2]
      · rintro (rfl | rfl)
        · simp [P₁, twoQubitBiasedPMF, i₀]
        · simp [P₁, twoQubitBiasedPMF, i₀, i₁, hne.symm]; norm_num
    rw [hfilt, Finset.card_pair hne]

/-- **Public joint non-vacuity witness across all five Pauli task specifications**:
Unconditionally exhibits non-degenerate intended-domain quantum algorithms satisfying
`IsPauliLearner`, `IsPauliWhiteNoiseTester`, `IsPauliEntropyEstimator`,
`IsPauliSupportSizeEstimator`, and `IsPauliDiamondEstimator` at nontrivial accuracy `ε ≤ 1/2` and
failure probability `δ ≤ 1/3`. -/
theorem pauli_specifications_jointly_inhabited :
    (∃ (M : ℕ) (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm 2 M Ω)
      (decode : Ω → PMF (Fin 2 → Fin 4)), IsPauliLearner alg decode 2 (1 / 2) (1 / 3)) ∧
    (∃ (M : ℕ) (alg : AdaptiveQuantumAlgorithm 2 M Bool),
      IsPauliWhiteNoiseTester alg 2 (1 / 4)) ∧
    (∃ (n M : ℕ) (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n M Ω)
      (decodeH decodeS : Ω → ℝ),
      2 ≤ n ∧
      IsPauliEntropyEstimator alg decodeH (1 / 4) (1 / 3) ∧
      IsPauliSupportSizeEstimator alg decodeS (1 / 4) (1 / 3)) ∧
    (∃ (n N : ℕ) (Ω : Type) (_ : Fintype Ω) (alg : TwoChannelAdaptiveAlgorithm n N N Ω)
      (decode : Ω → ℝ),
      2 ≤ n ∧ IsPauliDiamondEstimator alg decode (1 / 4) (1 / 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (corollary_tight_bound_learning_regime4 (n := 2) (by omega) (p := 2) le_rfl).1
      (ε := 1 / 2) (by norm_num) (by norm_num) (M := 12) (by norm_num)
    exact ⟨12, h⟩
  · have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    have hreg : (2 : ℝ) ^ (-(2 * (2 : ℕ) * ((2 : ℝ) - 1) / 2)) ≤ (1 / 4 : ℝ) := by
      have hexp : -(2 * ((2 : ℕ) : ℝ) * ((2 : ℝ) - 1) / 2) = (-2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]; norm_num
    have hM : 200 * (4 / (1 / 4 : ℝ)) ^ ((2 : ℝ) / (2 * ((2 : ℝ) - 1))) + 1 ≤ (3201 : ℕ) := by
      have hexp : (2 : ℝ) / (2 * ((2 : ℝ) - 1)) = 1 := by norm_num
      rw [hexp, Real.rpow_one]; norm_num
    have hT := (corollary_testing_white_noise_le_two (n := 2) (by omega)
      (p := 2) (by norm_num) le_rfl).1 (ε := 1 / 4) (by norm_num) (by norm_num)
      hreg (M := 3201) (by omega) hM
    rw [h2] at hT
    exact ⟨3201, hT⟩
  · obtain ⟨n₀, α, γ, hα, hγ, hup⟩ := corollary3_5_pauli_noise_level_upper
    let n : ℕ := max n₀ (max 2 (Nat.ceil (2 / α)))
    have hn_ge : n₀ ≤ n := le_max_left _ _
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnα : (2 : ℝ) ≤ (n : ℝ) * α := by
      have h1 : (Nat.ceil (2 / α) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 := (Nat.le_ceil (2 / α)).trans h1
      have := (div_le_iff₀ hα).mp h2
      linarith only [this]
    have hexp_le : Real.exp (-(4 : ℝ) ^ ((n : ℝ) * α)) ≤ 1 / 3 := by
      have h4_ge : (4 : ℝ) ≤ (4 : ℝ) ^ ((n : ℝ) * α) := by
        calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
          _ ≤ (4 : ℝ) ^ ((n : ℝ) * α) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hnα])
      have h3e : (3 : ℝ) ≤ Real.exp 4 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (3 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h3e' : (3 : ℝ) ≤ Real.exp ((4 : ℝ) ^ ((n : ℝ) * α)) :=
        h3e.trans (Real.exp_le_exp.mpr h4_ge)
      rw [Real.exp_neg, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h3e'
    obtain ⟨Ω, _, alg, dH, dS, hH, hS, _⟩ := hup n hn_ge (1 / 4) (by norm_num) (by norm_num)
    refine ⟨n, _, Ω, inferInstance, alg, dH, dS, hn2, ?_, ?_⟩
    · rw [isPauliEntropyEstimator_iff] at hH ⊢
      exact fun P => (hH P).trans hexp_le
    · rw [isPauliSupportSizeEstimator_iff] at hS ⊢
      exact fun P hmin => (hS P hmin).trans hexp_le
  · obtain ⟨n₀, α, γ, hα, hγ, hup⟩ := corollary4_6_pauli_diamond_upper
    let n : ℕ := max n₀ (max 2 (Nat.ceil (2 / α)))
    have hn_ge : n₀ ≤ n := le_max_left _ _
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnα : (2 : ℝ) ≤ (n : ℝ) * α := by
      have h1 : (Nat.ceil (2 / α) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 := (Nat.le_ceil (2 / α)).trans h1
      have := (div_le_iff₀ hα).mp h2
      linarith only [this]
    have hexp_le : Real.exp (-(4 : ℝ) ^ ((n : ℝ) * α)) ≤ 1 / 3 := by
      have h4_ge : (4 : ℝ) ≤ (4 : ℝ) ^ ((n : ℝ) * α) := by
        calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
          _ ≤ (4 : ℝ) ^ ((n : ℝ) * α) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hnα])
      have h3e : (3 : ℝ) ≤ Real.exp 4 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (3 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h3e' : (3 : ℝ) ≤ Real.exp ((4 : ℝ) ^ ((n : ℝ) * α)) :=
        h3e.trans (Real.exp_le_exp.mpr h4_ge)
      rw [Real.exp_neg, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h3e'
    obtain ⟨Ω, _, alg, dec, hD⟩ := hup n hn_ge (1 / 4) (by norm_num) (by norm_num)
    refine ⟨n, _, Ω, inferInstance, alg, dec, hn2, ?_⟩
    rw [isPauliDiamondEstimator_iff] at hD ⊢
    exact fun P₁ P₂ => (hD P₁ P₂).trans hexp_le

end

end Papers.arxiv_2403_09033
