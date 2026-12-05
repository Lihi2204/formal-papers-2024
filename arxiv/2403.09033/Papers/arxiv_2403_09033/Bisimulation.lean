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

public import CslibFrontier.Foundations.Quantum.Bell
public import Papers.arxiv_2403_09033.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Bell-Measurement Sampling, Bisimulation, and Non-Adaptivity

This module formalizes Section 2 of Xuan Du Trinh and Nengkun Yu,
*"Adaptivity is not helpful for Pauli channel learning"* (`arXiv:2403.09033`):

## Main definitions

- `bellBasis`, `nBellState`, `nBellPOVM`: Single-qubit Bell basis `|σ₀⟩, |σ₁⟩, |σ₂⟩, |σ₃⟩`
  (`main.tex:313-316`) and the `n`-qubit Bell basis `{|τ_i⟩}` and projective POVM.
- `bellSamplingAlgorithm`: Single-query Bell-measurement sampling circuit (`main.tex:323-345`).
- `classicalPostProcess`, `nonAdaptiveBellAlgorithm`: Exact classical simulation of any
  `M`-query adaptive quantum algorithm and its non-adaptive `M`-query Bell-measurement realization.

## Main results

- `choiState_pauliChannel`, `bellMeasurement_pauliChannel`: Lemma 1 (`lemma sample`,
  `main.tex:339-354`).
- `pauliChannel_simulated_by_pmf`, `bisimulation_one_sample_one_query`: Theorem 1
  (`theorem: main bisimulation`, `main.tex:192-199, 357-362`).
- `outputDist_eq_iid_bind`, `nonAdaptiveBellAlgorithm_outputDist`: Exact equivalence between
  `M`-query adaptive quantum algorithms, `M`-query non-adaptive Bell-measurement algorithms, and
  `M`-sample classical post-processing.
- `tight_bounds_of_sampling`: Lemma 2 (`lemma: tight bound of sampling`, `main.tex:390-413`),
  with `not_exists_pauli_state_cloner` (no-cloning via `Cslib.Quantum.not_exists_kraus_clone`).
- `adaptivity_not_helpful`, `exists_pauliLearner_iff_exists_classicalLearner`,
  `exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester`: Theorem 2
  (`theorem: adaptivity is not useful`, `main.tex:204-207, 416-420`).
-/

public section

namespace Papers.arxiv_2403_09033

open scoped BigOperators ComplexOrder Matrix Kronecker ENNReal
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Bell basis and `n`-qubit Bell states (`main.tex:313-322`) -/

/-- The four single-qubit Bell states `|σ₀⟩ = |Φ⁺⟩`, `|σ₁⟩ = |Ψ⁺⟩`, `|σ₂⟩ = |Ψ⁻⟩`,
`|σ₃⟩ = |Φ⁻⟩` (`main.tex:313-316`). -/
noncomputable def bellBasis (a : Fin 4) : EuclideanSpace ℂ (Bool × Bool) :=
  let phase : ℂ := if a = 2 then -Complex.I else 1
  phase • WithLp.toLp 2 (((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix a) *ᵥ bell.ofLp)

theorem bellBasis_apply (a : Fin 4) (b c : Bool) :
    (bellBasis a).ofLp (b, c) =
      (if a = 2 then -Complex.I else 1) *
        ((((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliMatrix a) *ᵥ bell.ofLp) (b, c)) := by
  unfold bellBasis; rfl

theorem bellBasis_zero_eq : bellBasis 0 = bell := by
  ext ⟨b, c⟩
  rw [bellBasis_apply]
  simp [pauliMatrix_zero]

theorem bellBasis_one_apply (b c : Bool) :
    (bellBasis 1).ofLp (b, c) = if b = !c then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [bellBasis_apply]
  simp only [Fin.reduceEq, ↓reduceIte, one_mul, Matrix.one_kronecker_mulVec_apply,
    pauliMatrix_one, pauliX_mulVec, bell_apply]

theorem bellBasis_two_apply (b c : Bool) :
    (bellBasis 2).ofLp (b, c) =
      if b = !c then (if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
  rw [bellBasis_apply, Matrix.one_kronecker_mulVec_apply]
  cases b <;> cases c <;>
    simp [Matrix.mulVec, dotProduct, pauliMatrix_two_apply, bell_apply, ← mul_assoc]

theorem bellBasis_three_apply (b c : Bool) :
    (bellBasis 3).ofLp (b, c) =
      if b = c then (if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
  rw [bellBasis_apply]
  simp only [Fin.reduceEq, ↓reduceIte, one_mul, Matrix.one_kronecker_mulVec_apply,
    pauliMatrix_three, pauliZ_mulVec, bell_apply]
  cases b <;> cases c <;> simp

/-- The `n`-qubit Bell state `|τ_i⟩ = (I ⊗ τ_i) |Φ_n⟩` (`main.tex:347-352`). -/
noncomputable def nBellState (n : ℕ) (i : Fin n → Fin 4) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2
    (((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n i) *ᵥ
      (maxEntangled (Fin n → Bool)).ofLp)

theorem nBellState_ofLp (n : ℕ) (i : Fin n → Fin 4) :
    (nBellState n i).ofLp =
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n i) *ᵥ
        (maxEntangled (Fin n → Bool)).ofLp := by
  unfold nBellState; rfl

theorem nBellState_apply (n : ℕ) (i : Fin n → Fin 4) (x y : Fin n → Bool) :
    (nBellState n i).ofLp (x, y) =
      nPauliOp n i y x * (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) := by
  rw [nBellState_ofLp, Matrix.one_kronecker_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, maxEntangled_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · intro z _ hz
    simp [hz.symm]
  · simp

private lemma star_mulVec_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) := by
  calc star (A *ᵥ v) ⬝ᵥ (B *ᵥ v)
      = ∑ x : ι, ∑ b : ι, ∑ c : ι, star (A x b) * star (v b) * (B x c * v c) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b : ι, ∑ x : ι, ∑ c : ι, star (A x b) * star (v b) * (B x c * v c) := Finset.sum_comm
    _ = ∑ b : ι, ∑ c : ι, ∑ x : ι, star (A x b) * star (v b) * (B x c * v c) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun x _ => by ring

theorem star_nBellState_dotProduct (n : ℕ) (i j : Fin n → Fin 4) :
    star (nBellState n i).ofLp ⬝ᵥ (nBellState n j).ofLp = if i = j then 1 else 0 := by
  rw [nBellState_ofLp, nBellState_ofLp, star_mulVec_dotProduct_mulVec]
  have hconj :
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n i)ᴴ *
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n j) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ ((nPauliOp n i)ᴴ * nPauliOp n j) := by
    have hc :
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n i)ᴴ =
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ (nPauliOp n i)ᴴ := by
      ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
      have hH := congr_fun (congr_fun (nPauliOp_conjTranspose n i) v₁) v₂
      rw [Matrix.conjTranspose_apply] at hH
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        star_mul', nPauliOp_conjTranspose, ← hH]
      by_cases hu : u₁ = u₂
      · subst hu; simp
      · simp [hu, Ne.symm hu]
    rw [hc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hconj, star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace, Matrix.transpose_one,
    Matrix.one_mul, trace_nPauliOp_mul]
  have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 ^ n : ℂ) := by
    simp
  rw [hcard]
  have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  split_ifs
  · exact div_self h2n
  · exact zero_div _

theorem norm_nBellState (n : ℕ) (i : Fin n → Fin 4) : ‖nBellState n i‖ = 1 := by
  have hsq : ‖nBellState n i‖ ^ 2 = 1 := by
    have htr := trace_pureState (nBellState n i)
    have hdot : (pureState (nBellState n i)).trace =
        star (nBellState n i).ofLp ⬝ᵥ (nBellState n i).ofLp := by
      simp [Matrix.trace, Matrix.diag, pureState_apply, dotProduct, mul_comm]
    rw [hdot, star_nBellState_dotProduct] at htr
    simp only [↓reduceIte] at htr
    exact_mod_cast htr.symm
  nlinarith [norm_nonneg (nBellState n i)]

theorem pureState_nBellState_eq (n : ℕ) (i : Fin n → Fin 4) :
    pureState (nBellState n i) =
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n i) *
        pureState (maxEntangled (Fin n → Bool)) *
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n i)ᴴ := by
  have h := densityConj_pureState
    ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n i)
    (maxEntangled (Fin n → Bool))
  rw [densityConj_apply] at h
  have hv :
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ nPauliOp n i).toEuclideanLin
        (maxEntangled (Fin n → Bool)) = nBellState n i := by
    ext p
    rw [nBellState_ofLp]
    rfl
  rw [hv] at h
  exact h.symm

theorem sum_pureState_nBellState (n : ℕ) :
    ∑ i : Fin n → Fin 4, pureState (nBellState n i) = 1 := by
  have hcard : Fintype.card ((Fin n → Bool) × (Fin n → Bool)) = Fintype.card (Fin n → Fin 4) := by
    simp [Fintype.card_prod, ← mul_pow]
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Fin 4) := Fintype.equivOfCardEq hcard
  let U : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.of fun p q => (nBellState n (e q)).ofLp p
  have hUU : Uᴴ * U = 1 := by
    ext q₁ q₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ p, Uᴴ q₁ p * U p q₂) =
        star (nBellState n (e q₁)).ofLp ⬝ᵥ (nBellState n (e q₂)).ofLp := by
      simp [U, Matrix.conjTranspose_apply, dotProduct]
    rw [hdot, star_nBellState_dotProduct]
    simp [e.injective.eq_iff]
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  ext p₁ p₂
  have hent := congr_fun (congr_fun hUU' p₁) p₂
  rw [Matrix.mul_apply] at hent
  rw [Matrix.sum_apply, ← hent]
  symm
  refine Fintype.sum_equiv e (fun j => U p₁ j * Uᴴ j p₂)
    (fun i => pureState (nBellState n i) p₁ p₂) fun j => ?_
  simp [U, pureState_apply, Matrix.conjTranspose_apply]

theorem trace_pureState_nBellState_mul (n : ℕ) (i j : Fin n → Fin 4) :
    (pureState (nBellState n i) * pureState (nBellState n j)).trace =
      if i = j then 1 else 0 := by
  have hmul : pureState (nBellState n i) * pureState (nBellState n j) =
      (star (nBellState n i).ofLp ⬝ᵥ (nBellState n j).ofLp) •
        Matrix.of (fun p q => (nBellState n i).ofLp p * star ((nBellState n j).ofLp q)) := by
    ext p q
    simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, dotProduct]
    calc ∑ r, (nBellState n i).ofLp p * star ((nBellState n i).ofLp r) *
            ((nBellState n j).ofLp r * star ((nBellState n j).ofLp q))
        = ∑ r, (star ((nBellState n i).ofLp r) * (nBellState n j).ofLp r) *
            ((nBellState n i).ofLp p * star ((nBellState n j).ofLp q)) :=
          Finset.sum_congr rfl fun r _ => by ring
      _ = (∑ r, star ((nBellState n i).ofLp r) * (nBellState n j).ofLp r) *
            ((nBellState n i).ofLp p * star ((nBellState n j).ofLp q)) :=
          (Finset.sum_mul _ _ _).symm
  rw [hmul, Matrix.trace_smul, smul_eq_mul, star_nBellState_dotProduct]
  split_ifs with hij
  · subst hij
    have htr : (Matrix.of (fun p q => (nBellState n i).ofLp p *
        star ((nBellState n i).ofLp q))).trace = (pureState (nBellState n i)).trace := by
      congr 1; ext p q; simp [pureState_apply]
    rw [htr, trace_pureState, norm_nBellState]
    norm_num
  · simp

/-- The `n`-qubit Bell measurement POVM `{|τ_i⟩⟨τ_i|}_{i ∈ {0,1,2,3}^n}` (`main.tex:338-354`). -/
noncomputable def nBellPOVM (n : ℕ) :
    POVM (Fin n → Fin 4) ((Fin n → Bool) × (Fin n → Bool)) where
  effect i := pureState (nBellState n i)
  posSemidef i := posSemidef_pureState (nBellState n i)
  sum_effect := sum_pureState_nBellState n

@[simp]
theorem nBellPOVM_effect (n : ℕ) (i : Fin n → Fin 4) :
    (nBellPOVM n).effect i = pureState (nBellState n i) := by
  unfold nBellPOVM; rfl

/-! ### Lemma 1 (`lemma sample`, `main.tex:339-354`) -/

/-- The Choi state of an `n`-qubit Pauli channel `𝒫` is diagonal in the `n`-qubit Bell basis:
`(I_A ⊗ 𝒫)(|Φ_n⟩⟨Φ_n|) = ∑_i P(i) |τ_i⟩⟨τ_i|` (`main.tex:349-352`). -/
theorem choiState_pauliChannel {n : ℕ} (P : PMF (Fin n → Fin 4)) :
    extendChannel (Fin n → Bool) (pauliChannelLin P) (pureState (maxEntangled (Fin n → Bool))) =
      ∑ i : Fin n → Fin 4, ((P i).toReal : ℂ) • pureState (nBellState n i) := by
  rw [extendChannel_pauliChannel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pureState_nBellState_eq]

/-- **Lemma 1 (`lemma sample`, `main.tex:339-345`)**: Performing `n` Bell measurements on
`(I_A ⊗ 𝒫)(|Φ_n⟩⟨Φ_n|)` produces outcome `i ∈ {0,1,2,3}^n` with exact probability `P(i)`. -/
theorem bellMeasurement_pauliChannel {n : ℕ} (P : PMF (Fin n → Fin 4)) :
    (nBellPOVM n).measureDensity
      (extendChannel (Fin n → Bool) (pauliChannelLin P) (pureState (maxEntangled (Fin n → Bool))))
      (extendChannel_pauliChannel_isDensityMatrix (Fin n → Bool) P
        (isDensityMatrix_pureState norm_maxEntangled)) = P := by
  ext i
  rw [POVM.measureDensity_apply, POVM.densityProb, choiState_pauliChannel, nBellPOVM_effect]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ j : Fin n → Fin 4,
      (pureState (nBellState n i) * (((P j).toReal : ℂ) • pureState (nBellState n j))).trace =
        if j = i then ((P i).toReal : ℂ) else 0 := fun j => by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pureState_nBellState_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, Complex.ofReal_re,
    ENNReal.ofReal_toReal (P.apply_ne_top i)]

/-! ### Classical simulation of arbitrary `M`-query adaptive quantum algorithms -/

/-- State of an `M`-query adaptive quantum algorithm along a fixed deterministic trajectory
`v : Fin M → Fin n → Fin 4` of Pauli operators `τ_{v(0)}, ..., τ_{v(M-1)}`. -/
noncomputable def trajStateAt {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4) :
    (t : ℕ) → t ≤ M →
      Matrix (Fin alg.ancillaDim × (Fin n → Bool)) (Fin alg.ancillaDim × (Fin n → Bool)) ℂ
  | 0, _ => (alg.step 0).apply alg.initState
  | t + 1, ht =>
      (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).apply
        (((1 : Matrix (Fin alg.ancillaDim) (Fin alg.ancillaDim) ℂ) ⊗ₖ
            nPauliOp n (v ⟨t, ht⟩)) *
          trajStateAt alg v t (Nat.le_of_succ_le ht) *
          ((1 : Matrix (Fin alg.ancillaDim) (Fin alg.ancillaDim) ℂ) ⊗ₖ
            nPauliOp n (v ⟨t, ht⟩))ᴴ)

theorem isDensityMatrix_trajStateAt {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4) :
    ∀ (t : ℕ) (ht : t ≤ M), IsDensityMatrix (trajStateAt alg v t ht)
  | 0, _ => (alg.step 0).isDensityMatrix_apply alg.initState_isDensity
  | t + 1, ht =>
    (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).isDensityMatrix_apply
      ((isDensityMatrix_trajStateAt alg v t (Nat.le_of_succ_le ht)).conj_unitary
        (one_kronecker_nPauliOp_mem_unitaryGroup (Fin alg.ancillaDim) (v ⟨t, ht⟩)))

theorem trajStateAt_zero {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4) :
    trajStateAt alg v 0 (Nat.zero_le _) = (alg.step 0).apply alg.initState := by
  unfold trajStateAt; rfl

theorem trajStateAt_succ {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4)
    (t : ℕ) (ht : t + 1 ≤ M) :
    trajStateAt alg v (t + 1) ht =
      (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩).apply
        (((1 : Matrix (Fin alg.ancillaDim) (Fin alg.ancillaDim) ℂ) ⊗ₖ
            nPauliOp n (v ⟨t, ht⟩)) *
          trajStateAt alg v t (Nat.le_of_succ_le ht) *
          ((1 : Matrix (Fin alg.ancillaDim) (Fin alg.ancillaDim) ℂ) ⊗ₖ
            nPauliOp n (v ⟨t, ht⟩))ᴴ) := by
  rw [trajStateAt]

/-- Final trajectory density matrix when query `t` is replaced by the fixed Pauli operator
`τ_{v(t)}`. -/
noncomputable def trajState {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4) :
    Matrix (Fin alg.ancillaDim × (Fin n → Bool)) (Fin alg.ancillaDim × (Fin n → Bool)) ℂ :=
  trajStateAt alg v M le_rfl

theorem trajState_eq {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4) :
    trajState alg v = trajStateAt alg v M le_rfl := by
  unfold trajState; rfl

theorem isDensityMatrix_trajState {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4) :
    IsDensityMatrix (trajState alg v) :=
  isDensityMatrix_trajStateAt alg v M le_rfl

private lemma trajStateAt_congr {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v w : Fin M → Fin n → Fin 4) :
    ∀ (t : ℕ) (ht : t ≤ M), (∀ j : Fin t, v ⟨j.1, lt_of_lt_of_le j.2 ht⟩ =
      w ⟨j.1, lt_of_lt_of_le j.2 ht⟩) →
      trajStateAt alg v t ht = trajStateAt alg w t ht
  | 0, _, _ => rfl
  | t + 1, ht, hvw => by
    unfold trajStateAt
    have hprev := trajStateAt_congr alg v w t (Nat.le_of_succ_le ht) fun j =>
      hvw ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    have hlast := hvw ⟨t, Nat.lt_succ_self t⟩
    rw [hprev, hlast]

private lemma stateAfter_eq_sum_traj {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) :
    ∀ (t : ℕ) (ht : t ≤ M),
      alg.stateAfter P t ht =
        ∑ u : Fin t → Fin n → Fin 4,
          ((iid P t u).toReal : ℂ) •
            trajStateAt alg (fun j => if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0) t ht
  | 0, ht => by
    rw [AdaptiveQuantumAlgorithm.stateAfter_zero]
    simp [trajStateAt, Finset.univ_unique, iid_apply]
  | t + 1, ht => by
    have ih := stateAfter_eq_sum_traj alg P t (Nat.le_of_succ_le ht)
    rw [AdaptiveQuantumAlgorithm.stateAfter_succ, ih, map_sum]
    have hsmul : ∀ u : Fin t → Fin n → Fin 4,
        extendChannel (Fin alg.ancillaDim) (pauliChannelLin P)
          (((iid P t u).toReal : ℂ) •
            trajStateAt alg (fun j => if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0) t
              (Nat.le_of_succ_le ht)) =
        ∑ a : Fin n → Fin 4,
          (((iid P t u).toReal : ℂ) * ((P a).toReal : ℂ)) •
            (((1 : Matrix (Fin alg.ancillaDim) (Fin alg.ancillaDim) ℂ) ⊗ₖ nPauliOp n a) *
              trajStateAt alg (fun j => if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0) t
                (Nat.le_of_succ_le ht) *
              ((1 : Matrix (Fin alg.ancillaDim) (Fin alg.ancillaDim) ℂ) ⊗ₖ nPauliOp n a)ᴴ) := by
      intro u
      rw [map_smul, extendChannel_pauliChannel, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul]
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
    have hiid : ((iid P t u).toReal : ℂ) * ((P a).toReal : ℂ) =
        ((iid P (t + 1) (e (u, a))).toReal : ℂ) := by
      rw [← Complex.ofReal_mul, ← ENNReal.toReal_mul]
      congr 2
      rw [iid_apply, iid_apply, Fin.prod_univ_castSucc]
      simp [e, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hiid]
    congr 1
    symm
    rw [trajStateAt]
    have ha : (if h : t < t + 1 then e (u, a) ⟨t, h⟩ else fun _ => 0) = a := by
      simp [e, Fin.snoc]
    rw [ha]
    have hprev :
        trajStateAt alg (fun j => if h : j.1 < t + 1 then e (u, a) ⟨j.1, h⟩ else fun _ => 0) t
            (Nat.le_of_succ_le ht) =
          trajStateAt alg (fun j => if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0) t
            (Nat.le_of_succ_le ht) := by
      refine trajStateAt_congr alg _ _ t (Nat.le_of_succ_le ht) fun j => ?_
      have hj1 : j.1 < t := j.2
      have hj2 : j.1 < t + 1 := Nat.lt_succ_of_lt j.2
      simp only [hj1, hj2, ↓reduceDIte, e, Equiv.coe_fn_mk, Fin.snoc, cast_eq]
      rfl
    rw [hprev]

/-- **Multilinearity of `M`-query adaptive quantum circuits**: the final density matrix of any
`M`-query adaptive quantum algorithm on `pauliChannel P` is the `P^{\otimes M}`-mixture of the
fixed trajectory density matrices `trajState alg v`. -/
theorem finalState_eq_sum_iid {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) :
    alg.finalState P =
      ∑ v : Fin M → Fin n → Fin 4, ((iid P M v).toReal : ℂ) • trajState alg v := by
  rw [AdaptiveQuantumAlgorithm.finalState_eq, stateAfter_eq_sum_traj alg P M le_rfl]
  unfold trajState
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine trajStateAt_congr alg _ _ M le_rfl fun j => ?_
  simp [j.2]

/-- The classical randomized post-processing kernel `T : (Fin M → Fin n → Fin 4) → PMF Ω`
associated to an `M`-query adaptive quantum algorithm `alg` (independent of the channel `P`). -/
noncomputable def classicalPostProcess {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4) : PMF Ω :=
  alg.meas.measureDensity (trajState alg v) (isDensityMatrix_trajState alg v)

theorem classicalPostProcess_apply {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (v : Fin M → Fin n → Fin 4) (ω : Ω) :
    classicalPostProcess alg v ω = ENNReal.ofReal (alg.meas.densityProb (trajState alg v) ω) := by
  unfold classicalPostProcess
  exact alg.meas.measureDensity_apply (trajState alg v) (isDensityMatrix_trajState alg v) ω

/-- **Exact classical simulation of any `M`-query adaptive quantum algorithm**: running `alg` on
`pauliChannel P` yields the exact same output distribution as drawing `M` i.i.d. samples from `P`
and applying the channel-independent classical post-processing kernel `classicalPostProcess alg`. -/
theorem outputDist_eq_iid_bind {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (P : PMF (Fin n → Fin 4)) :
    alg.outputDist P = (iid P M).bind (classicalPostProcess alg) := by
  ext ω
  rw [AdaptiveQuantumAlgorithm.outputDist_apply, finalState_eq_sum_iid, POVM.densityProb]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hre : (∑ v : Fin M → Fin n → Fin 4,
      (alg.meas.effect ω * (((iid P M v).toReal : ℂ) • trajState alg v)).trace).re =
      ∑ v : Fin M → Fin n → Fin 4,
        (iid P M v).toReal * alg.meas.densityProb (trajState alg v) ω := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  rw [hre, PMF.bind_apply, tsum_fintype]
  have hnn : ∀ v : Fin M → Fin n → Fin 4,
      0 ≤ (iid P M v).toReal * alg.meas.densityProb (trajState alg v) ω := fun v =>
    mul_nonneg ENNReal.toReal_nonneg
      (alg.meas.densityProb_nonneg (isDensityMatrix_trajState alg v).posSemidef ω)
  rw [ENNReal.ofReal_sum_of_nonneg fun v _ => hnn v]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((iid P M).apply_ne_top v)]
  rw [classicalPostProcess, POVM.measureDensity_apply]

/-! ### Non-adaptive `M`-query Bell-measurement realization of any classical post-processor -/

private noncomputable def bellWriteResetChannel (n M : ℕ) (t : Fin M) :
    QuantumChannel
      (((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool))
      (((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool)) :=
  let idx := (Fin M → Fin n → Fin 4) × (Fin n → Fin 4)
  let e := Fintype.equivFin idx
  let K : idx →
      Matrix (((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool))
        (((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool)) ℂ := fun ⟨h, i⟩ =>
    Matrix.of fun ⟨⟨h₁, a₁⟩, b₁⟩ ⟨⟨h₂, a₂⟩, b₂⟩ =>
      (if h₁ = Function.update h t i then 1 else 0) *
        (if h₂ = h then 1 else 0) *
        (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
        star ((nBellState n i).ofLp (a₂, b₂))
  { krausCount := Fintype.card idx
    kraus := fun r => K (e.symm r)
    tracePreserving := by
      have hsum :
          (∑ r : Fin (Fintype.card idx), (K (e.symm r))ᴴ * K (e.symm r)) =
            ∑ hi : idx, (K hi)ᴴ * K hi :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hsum]
      ext ⟨⟨h₁, a₁⟩, b₁⟩ ⟨⟨h₂, a₂⟩, b₂⟩
      rw [Matrix.sum_apply, Matrix.one_apply]
      have hent : ∀ hi : idx,
          ((K hi)ᴴ * K hi) ((h₁, a₁), b₁) ((h₂, a₂), b₂) =
            (if h₁ = hi.1 then 1 else 0) * (if h₂ = hi.1 then 1 else 0) *
              pureState (nBellState n hi.2) (a₁, b₁) (a₂, b₂) := fun ⟨h, i⟩ => by
        rw [Matrix.mul_apply]
        have htr : ∑ p : ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool),
            (K (h, i))ᴴ ((h₁, a₁), b₁) p * K (h, i) p ((h₂, a₂), b₂) =
            (if h₁ = h then 1 else 0) * (if h₂ = h then 1 else 0) *
              (nBellState n i).ofLp (a₁, b₁) * star ((nBellState n i).ofLp (a₂, b₂)) *
              (∑ ab : (Fin n → Bool) × (Fin n → Bool),
                star ((maxEntangled (Fin n → Bool)).ofLp ab) *
                  (maxEntangled (Fin n → Bool)).ofLp ab) := by
          rw [Fintype.sum_prod_type]
          have hreind :
              (∑ p₁ : (Fin M → Fin n → Fin 4) × (Fin n → Bool), ∑ b : Fin n → Bool,
                (K (h, i))ᴴ ((h₁, a₁), b₁) (p₁, b) * K (h, i) (p₁, b) ((h₂, a₂), b₂)) =
              ∑ h' : Fin M → Fin n → Fin 4, ∑ ab : (Fin n → Bool) × (Fin n → Bool),
                (K (h, i))ᴴ ((h₁, a₁), b₁) ((h', ab.1), ab.2) *
                  K (h, i) ((h', ab.1), ab.2) ((h₂, a₂), b₂) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [Fintype.sum_prod_type]
          rw [hreind]
          rw [Finset.sum_eq_single (Function.update h t i)]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
            simp only [K, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, one_mul,
              mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
            split_ifs
            · simp only [star_mul', star_star]; ring
            · simp
            · simp
          · intro h' _ hh'
            refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
            simp [K, Matrix.conjTranspose_apply, hh']
          · simp
        rw [htr]
        have hnorm : (∑ ab : (Fin n → Bool) × (Fin n → Bool),
            star ((maxEntangled (Fin n → Bool)).ofLp ab) *
              (maxEntangled (Fin n → Bool)).ofLp ab) = 1 := by
          have htp := trace_pureState (maxEntangled (Fin n → Bool))
          rw [norm_maxEntangled] at htp
          have htp' : (pureState (maxEntangled (Fin n → Bool))).trace =
              ∑ ab : (Fin n → Bool) × (Fin n → Bool),
                star ((maxEntangled (Fin n → Bool)).ofLp ab) *
                  (maxEntangled (Fin n → Bool)).ofLp ab := by
            simp [Matrix.trace, Matrix.diag, pureState_apply, mul_comm]
          rw [← htp', htp]; norm_num
        rw [hnorm, mul_one, pureState_apply]
        ring
      have hrewrite :
          (∑ hi : idx, ((K hi)ᴴ * K hi) ((h₁, a₁), b₁) ((h₂, a₂), b₂)) =
            ∑ h : Fin M → Fin n → Fin 4, ∑ i : Fin n → Fin 4,
              (if h₁ = h then (1 : ℂ) else 0) * (if h₂ = h then 1 else 0) *
                pureState (nBellState n i) (a₁, b₁) (a₂, b₂) := by
        trans ∑ hi : idx, (if h₁ = hi.1 then (1 : ℂ) else 0) * (if h₂ = hi.1 then 1 else 0) *
            pureState (nBellState n hi.2) (a₁, b₁) (a₂, b₂)
        · exact Finset.sum_congr rfl fun hi _ => hent hi
        · exact Fintype.sum_prod_type _
      rw [hrewrite, Finset.sum_eq_single h₁]
      · simp only [↓reduceIte, one_mul]
        by_cases hh : h₁ = h₂
        · subst hh
          simp only [↓reduceIte, one_mul]
          have hsp := congr_fun (congr_fun (sum_pureState_nBellState n) (a₁, b₁)) (a₂, b₂)
          rw [Matrix.sum_apply, Matrix.one_apply] at hsp
          simpa [Prod.mk.injEq] using hsp
        · have hh' : h₂ ≠ h₁ := Ne.symm hh
          simp [hh, hh']
      · intro h _ hh
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hh.symm]
      · simp }

private noncomputable def classicalDiagState (n M : ℕ) (μ : PMF (Fin M → Fin n → Fin 4)) :
    Matrix
      (((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool))
      (((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool)) ℂ :=
  Matrix.of fun ⟨⟨h₁, a₁⟩, b₁⟩ ⟨⟨h₂, a₂⟩, b₂⟩ =>
    (if h₁ = h₂ then ((μ h₁).toReal : ℂ) else 0) *
      pureState (maxEntangled (Fin n → Bool)) (a₁, b₁) (a₂, b₂)

private lemma classicalDiagState_isDensity (n M : ℕ) (μ : PMF (Fin M → Fin n → Fin 4)) :
    IsDensityMatrix (classicalDiagState n M μ) := by
  have hsum : classicalDiagState n M μ =
      ∑ h : Fin M → Fin n → Fin 4, ((μ h).toReal : ℂ) •
        pureState (WithLp.toLp 2 fun
          p : ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool) =>
          (if p.1.1 = h then 1 else 0) *
            (maxEntangled (Fin n → Bool)).ofLp (p.1.2, p.2)) := by
    ext ⟨⟨h₁, a₁⟩, b₁⟩ ⟨⟨h₂, a₂⟩, b₂⟩
    rw [Matrix.sum_apply]
    simp only [classicalDiagState, Matrix.of_apply, Matrix.smul_apply, pureState_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single h₁]
    · by_cases hh : h₁ = h₂
      · subst hh; simp
      · simp [hh, Ne.symm hh]
    · intro h _ hh; simp [Ne.symm hh]
    · simp
  rw [hsum]
  refine ⟨?_, ?_⟩
  · have hps : ∀ h : Fin M → Fin n → Fin 4, (((μ h).toReal : ℂ) •
        pureState (WithLp.toLp 2 fun
          p : ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool) =>
          (if p.1.1 = h then 1 else 0) *
            (maxEntangled (Fin n → Bool)).ofLp (p.1.2, p.2))).PosSemidef := fun h => by
      simpa [Complex.real_smul] using (posSemidef_pureState _).smul ENNReal.toReal_nonneg
    clear hsum
    induction (Finset.univ : Finset (Fin M → Fin n → Fin 4)) using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hps a).add ih
  · rw [Matrix.trace_sum]
    have hterm : ∀ h : Fin M → Fin n → Fin 4,
        (((μ h).toReal : ℂ) •
          pureState (WithLp.toLp 2 fun
            p : ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool) =>
            (if p.1.1 = h then 1 else 0) *
              (maxEntangled (Fin n → Bool)).ofLp (p.1.2, p.2))).trace =
          ((μ h).toReal : ℂ) := fun h => by
      rw [Matrix.trace_smul, smul_eq_mul]
      have htr : (pureState (WithLp.toLp 2 fun
          p : ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool) =>
          (if p.1.1 = h then 1 else 0) *
            (maxEntangled (Fin n → Bool)).ofLp (p.1.2, p.2))).trace = 1 := by
        simp only [Matrix.trace, Matrix.diag, pureState_apply]
        rw [Fintype.sum_prod_type]
        have hre : (∑ x : (Fin M → Fin n → Fin 4) × (Fin n → Bool), ∑ b : Fin n → Bool,
            ((if x.1 = h then (1 : ℂ) else 0) * (maxEntangled (Fin n → Bool)).ofLp (x.2, b)) *
              star ((if x.1 = h then (1 : ℂ) else 0) *
                (maxEntangled (Fin n → Bool)).ofLp (x.2, b))) =
            ∑ h' : Fin M → Fin n → Fin 4, ∑ ab : (Fin n → Bool) × (Fin n → Bool),
              ((if h' = h then (1 : ℂ) else 0) * (maxEntangled (Fin n → Bool)).ofLp ab) *
                star ((if h' = h then (1 : ℂ) else 0) *
                  (maxEntangled (Fin n → Bool)).ofLp ab) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Fintype.sum_prod_type]
        rw [hre, Finset.sum_eq_single h]
        · simp only [↓reduceIte, one_mul]
          have htp := trace_pureState (maxEntangled (Fin n → Bool))
          rw [norm_maxEntangled] at htp
          simpa [Matrix.trace, Matrix.diag, pureState_apply] using htp
        · intro h' _ hh'; simp [hh']
        · simp
      rw [htr, mul_one]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← ENNReal.toReal_sum (fun h _ => μ.apply_ne_top h)]
    have hts : ∑ h : Fin M → Fin n → Fin 4, μ h = 1 := by simpa [tsum_fintype] using μ.tsum_coe
    rw [hts]
    simp

private lemma bellWriteReset_apply_pauli (n M : ℕ) (t : Fin M)
    (μ : PMF (Fin M → Fin n → Fin 4)) (P : PMF (Fin n → Fin 4)) :
    (bellWriteResetChannel n M t).apply
      (extendChannel ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) (pauliChannelLin P)
        (classicalDiagState n M μ)) =
      classicalDiagState n M (μ.bind fun h => P.map fun i => Function.update h t i) := by
  have hchoi :
      extendChannel ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) (pauliChannelLin P)
        (classicalDiagState n M μ) =
        Matrix.of fun ⟨⟨h₁, a₁⟩, b₁⟩ ⟨⟨h₂, a₂⟩, b₂⟩ =>
          (if h₁ = h₂ then ((μ h₁).toReal : ℂ) else 0) *
            (∑ i : Fin n → Fin 4, ((P i).toReal : ℂ) *
              pureState (nBellState n i) (a₁, b₁) (a₂, b₂)) := by
    ext ⟨⟨h₁, a₁⟩, b₁⟩ ⟨⟨h₂, a₂⟩, b₂⟩
    rw [extendChannel_apply, Matrix.of_apply]
    have hsub : (Matrix.of fun x y => classicalDiagState n M μ ((h₁, a₁), x) ((h₂, a₂), y)) =
        (if h₁ = h₂ then ((μ h₁).toReal : ℂ) else 0) •
          (Matrix.of fun x y => pureState (maxEntangled (Fin n → Bool)) (a₁, x) (a₂, y)) := by
      ext x y
      simp [classicalDiagState, Matrix.smul_apply]
    rw [hsub, map_smul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hch := congr_fun (congr_fun (choiState_pauliChannel P) (a₁, b₁)) (a₂, b₂)
    rw [extendChannel_apply, Matrix.sum_apply] at hch
    simpa [Matrix.smul_apply, smul_eq_mul] using hch
  rw [hchoi, QuantumChannel.apply_eq_sum]
  let idx := (Fin M → Fin n → Fin 4) × (Fin n → Fin 4)
  let e := Fintype.equivFin idx
  ext ⟨⟨h₁, a₁⟩, b₁⟩ ⟨⟨h₂, a₂⟩, b₂⟩
  rw [Matrix.sum_apply]
  trans ∑ hi : idx,
      (if h₁ = Function.update hi.1 t hi.2 then 1 else 0) *
        (if h₂ = Function.update hi.1 t hi.2 then 1 else 0) *
        ((μ hi.1).toReal : ℂ) * ((P hi.2).toReal : ℂ) *
        pureState (maxEntangled (Fin n → Bool)) (a₁, b₁) (a₂, b₂)
  · dsimp only [bellWriteResetChannel]
    refine Fintype.sum_equiv e.symm _ _ fun r => ?_
    set h := (e.symm r).1
    set i := (e.symm r).2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hinner : ∀ x : ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool),
        (∑ y : ((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool),
          ((if h₁ = Function.update h t i then (1 : ℂ) else 0) * (if y.1.1 = h then 1 else 0) *
            (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
              star ((nBellState n i).ofLp (y.1.2, y.2))) *
          ((if y.1.1 = x.1.1 then ((μ y.1.1).toReal : ℂ) else 0) *
            ∑ j : Fin n → Fin 4, ((P j).toReal : ℂ) *
              pureState (nBellState n j) (y.1.2, y.2) (x.1.2, x.2))) =
        (if h₁ = Function.update h t i then 1 else 0) * (if x.1.1 = h then 1 else 0) *
          ((μ h).toReal : ℂ) * ((P i).toReal : ℂ) *
          (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
            star ((nBellState n i).ofLp (x.1.2, x.2)) := by
      intro ⟨⟨hx, ax⟩, bx⟩
      rw [Fintype.sum_prod_type]
      have hre2 : (∑ p₁ : (Fin M → Fin n → Fin 4) × (Fin n → Bool), ∑ by_ : Fin n → Bool,
          ((if h₁ = Function.update h t i then (1 : ℂ) else 0) * (if p₁.1 = h then 1 else 0) *
            (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
              star ((nBellState n i).ofLp (p₁.2, by_))) *
          ((if p₁.1 = hx then ((μ p₁.1).toReal : ℂ) else 0) *
            ∑ j : Fin n → Fin 4, ((P j).toReal : ℂ) *
              pureState (nBellState n j) (p₁.2, by_) (ax, bx))) =
          ∑ hy : Fin M → Fin n → Fin 4, ∑ aby : (Fin n → Bool) × (Fin n → Bool),
            ((if h₁ = Function.update h t i then (1 : ℂ) else 0) * (if hy = h then 1 else 0) *
              (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
                star ((nBellState n i).ofLp aby)) *
            ((if hy = hx then ((μ hy).toReal : ℂ) else 0) *
              ∑ j : Fin n → Fin 4, ((P j).toReal : ℂ) *
                pureState (nBellState n j) aby (ax, bx)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun hy _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hre2, Finset.sum_eq_single h]
      · simp only [↓reduceIte, mul_one]
        by_cases hxh : hx = h
        · subst hxh
          simp only [↓reduceIte]
          have hpull :
              (∑ aby : (Fin n → Bool) × (Fin n → Bool),
                ((if h₁ = Function.update h t i then (1 : ℂ) else 0) *
                  (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
                    star ((nBellState n i).ofLp aby)) *
                (((μ h).toReal : ℂ) *
                  ∑ j : Fin n → Fin 4, ((P j).toReal : ℂ) *
                    pureState (nBellState n j) aby (ax, bx))) =
              (if h₁ = Function.update h t i then 1 else 0) * ((μ h).toReal : ℂ) *
                (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
                ∑ j : Fin n → Fin 4, ((P j).toReal : ℂ) *
                  (star (nBellState n i).ofLp ⬝ᵥ (nBellState n j).ofLp) *
                  star ((nBellState n j).ofLp (ax, bx)) := by
            rw [Finset.mul_sum]
            trans ∑ j : Fin n → Fin 4, ∑ aby : (Fin n → Bool) × (Fin n → Bool),
                ((if h₁ = Function.update h t i then (1 : ℂ) else 0) *
                  (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
                    star ((nBellState n i).ofLp aby)) *
                (((μ h).toReal : ℂ) *
                  (((P j).toReal : ℂ) * pureState (nBellState n j) aby (ax, bx)))
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun aby _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            · refine Finset.sum_congr rfl fun j _ => ?_
              simp only [dotProduct, pureState_apply, Pi.star_apply]
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun aby _ => ?_
              ring
          rw [hpull]
          simp_rw [star_nBellState_dotProduct]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, mul_one]; ring
          · intro j _ hj; simp [hj.symm]
          · simp
        · simp [Ne.symm hxh, hxh]
      · intro hy _ hhy; simp [hhy]
      · simp
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    have hre3 : (∑ p₁ : (Fin M → Fin n → Fin 4) × (Fin n → Bool), ∑ bx : Fin n → Bool,
        ((if h₁ = Function.update h t i then (1 : ℂ) else 0) * (if p₁.1 = h then 1 else 0) *
          ((μ h).toReal : ℂ) * ((P i).toReal : ℂ) *
          (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
            star ((nBellState n i).ofLp (p₁.2, bx))) *
        star ((if h₂ = Function.update h t i then (1 : ℂ) else 0) * (if p₁.1 = h then 1 else 0) *
          (maxEntangled (Fin n → Bool)).ofLp (a₂, b₂) *
            star ((nBellState n i).ofLp (p₁.2, bx)))) =
        ∑ hx : Fin M → Fin n → Fin 4, ∑ abx : (Fin n → Bool) × (Fin n → Bool),
          ((if h₁ = Function.update h t i then (1 : ℂ) else 0) * (if hx = h then 1 else 0) *
            ((μ h).toReal : ℂ) * ((P i).toReal : ℂ) *
            (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
              star ((nBellState n i).ofLp abx)) *
          star ((if h₂ = Function.update h t i then (1 : ℂ) else 0) * (if hx = h then 1 else 0) *
            (maxEntangled (Fin n → Bool)).ofLp (a₂, b₂) *
              star ((nBellState n i).ofLp abx)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun hx _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hre3, Finset.sum_eq_single h]
    · simp only [↓reduceIte, mul_one, star_mul', star_star]
      have hfac :
          (∑ abx : (Fin n → Bool) × (Fin n → Bool),
            ((if h₁ = Function.update h t i then (1 : ℂ) else 0) *
              ((μ h).toReal : ℂ) * ((P i).toReal : ℂ) *
              (maxEntangled (Fin n → Bool)).ofLp (a₁, b₁) *
                star ((nBellState n i).ofLp abx)) *
            ((if h₂ = Function.update h t i then (1 : ℂ) else 0) *
              star ((maxEntangled (Fin n → Bool)).ofLp (a₂, b₂)) *
                (nBellState n i).ofLp abx)) =
          (if h₁ = Function.update h t i then 1 else 0) *
            (if h₂ = Function.update h t i then 1 else 0) *
            ((μ h).toReal : ℂ) * ((P i).toReal : ℂ) *
            pureState (maxEntangled (Fin n → Bool)) (a₁, b₁) (a₂, b₂) *
            (star (nBellState n i).ofLp ⬝ᵥ (nBellState n i).ofLp) := by
        simp only [dotProduct, pureState_apply, Pi.star_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun abx _ => ?_
        split_ifs <;> simp
        ring
      have hstar_ite : ∀ (c : Prop) [Decidable c],
          star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := fun c _ => by
        split_ifs <;> simp
      simp_rw [hstar_ite]
      rw [hfac, star_nBellState_dotProduct]
      simp only [↓reduceIte, mul_one]
    · intro hx _ hhx; simp [hhx]
    · simp
  simp only [classicalDiagState, Matrix.of_apply]
  rw [← Finset.sum_mul]
  congr 1
  by_cases hh : h₁ = h₂
  · subst hh
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun h _ =>
      ENNReal.mul_ne_top (μ.apply_ne_top h) (PMF.apply_ne_top _ _))]
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun i _ => by
        split_ifs
        · exact P.apply_ne_top i
        · exact ENNReal.zero_ne_top)]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · rw [ite_eq_right_iff.mpr fun h => (hh h).elim]
    refine Finset.sum_eq_zero fun ⟨h, i⟩ _ => ?_
    by_cases h1 : h₁ = Function.update h t i
    · have h2 : h₂ ≠ Function.update h t i := fun h2 => hh (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]

/-- Non-adaptive `M`-query Bell-measurement algorithm realizing any classical randomized
post-processing kernel `T : (Fin M → Fin n → Fin 4) → PMF Ω`.

At each of the `M` rounds, the algorithm independently feeds one half of a fresh maximally
entangled state `|Φ_n⟩` through `𝒫`, performs an `n`-qubit Bell measurement, records the outcome
in a classical register (never conditioning any quantum operation on previous outcomes), and
finally applies `T` to the collected `M` i.i.d. samples. -/
noncomputable def nonAdaptiveBellAlgorithm (n M : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M → Fin n → Fin 4) → PMF Ω) : AdaptiveQuantumAlgorithm n M Ω :=
  let anc := (Fin M → Fin n → Fin 4) × (Fin n → Bool)
  let e : Fin (Fintype.card anc) ≃ anc := (Fintype.equivFin anc).symm
  let eProd : (Fin (Fintype.card anc) × (Fin n → Bool)) ≃ (anc × (Fin n → Bool)) :=
    e.prodCongr (Equiv.refl (Fin n → Bool))
  let init0 : Matrix (anc × (Fin n → Bool)) (anc × (Fin n → Bool)) ℂ :=
    classicalDiagState n M (PMF.pure fun _ _ => 0)
  { ancillaDim := Fintype.card anc
    ancillaDim_pos := Fintype.card_pos
    initState := init0.submatrix eProd eProd
    initState_isDensity := by
      have hd := classicalDiagState_isDensity n M (PMF.pure fun _ _ => 0)
      refine ⟨hd.posSemidef.submatrix eProd, ?_⟩
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact (Fintype.sum_equiv eProd _ _ fun _ => rfl).trans hd.trace_eq_one
    step := fun s =>
      if hs : s.1 = 0 then QuantumChannel.id _
      else
        let t : Fin M := ⟨s.1 - 1, by omega⟩
        let C := bellWriteResetChannel n M t
        { krausCount := C.krausCount
          kraus := fun r => (C.kraus r).submatrix eProd eProd
          tracePreserving := by
            ext p q
            have htp := congr_fun (congr_fun C.tracePreserving (eProd p)) (eProd q)
            rw [Matrix.sum_apply, Matrix.one_apply]
            rw [Matrix.sum_apply, Matrix.one_apply] at htp
            have heq : (∑ r : Fin C.krausCount,
                ((C.kraus r).submatrix eProd eProd)ᴴ * (C.kraus r).submatrix eProd eProd) p q =
                (∑ r : Fin C.krausCount, (C.kraus r)ᴴ * C.kraus r) (eProd p) (eProd q) := by
              simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.submatrix_apply]
              refine Finset.sum_congr rfl fun r _ => ?_
              exact Fintype.sum_equiv eProd _ _ fun _ => rfl
            rw [← Matrix.sum_apply, heq, Matrix.sum_apply, htp]
            simp only [eProd.injective.eq_iff] }
    meas :=
      { effect := fun ω =>
          Matrix.diagonal fun p : Fin (Fintype.card anc) × (Fin n → Bool) =>
            ((T (e p.1).1 ω).toReal : ℂ)
        posSemidef := fun ω =>
          Matrix.posSemidef_diagonal_iff.mpr fun p => by simp
        sum_effect := by
          ext p q
          rw [Matrix.sum_apply, Matrix.one_apply]
          simp only [Matrix.diagonal_apply]
          by_cases hpq : p = q
          · subst hpq
            simp only [↓reduceIte]
            rw [← Complex.ofReal_sum,
              ← ENNReal.toReal_sum (fun ω _ => (T (e p.1).1).apply_ne_top ω)]
            have hts : ∑ ω : Ω, T (e p.1).1 ω = 1 := by
              simpa [tsum_fintype] using (T (e p.1).1).tsum_coe
            rw [hts]
            simp
          · simp [hpq] } }

private noncomputable abbrev bellAncEquiv (n M : ℕ) :
    (Fin (Fintype.card ((Fin M → Fin n → Fin 4) × (Fin n → Bool))) × (Fin n → Bool)) ≃
      (((Fin M → Fin n → Fin 4) × (Fin n → Bool)) × (Fin n → Bool)) :=
  (Fintype.equivFin ((Fin M → Fin n → Fin 4) × (Fin n → Bool))).symm.prodCongr
    (Equiv.refl (Fin n → Bool))

private lemma nonAdaptiveBellAlgorithm_step_classicalDiag (n M : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M → Fin n → Fin 4) → PMF Ω) (P : PMF (Fin n → Fin 4))
    (μ : PMF (Fin M → Fin n → Fin 4)) (t : ℕ) (ht : t + 1 ≤ M) :
    ((nonAdaptiveBellAlgorithm n M T).step ⟨t + 1, Nat.succ_lt_succ ht⟩).apply
        (extendChannel (Fin (nonAdaptiveBellAlgorithm n M T).ancillaDim) (pauliChannelLin P)
          ((classicalDiagState n M μ).submatrix (bellAncEquiv n M) (bellAncEquiv n M))) =
      (classicalDiagState n M (μ.bind fun h => P.map fun i => Function.update h ⟨t,
        ht⟩ i)).submatrix
        (bellAncEquiv n M) (bellAncEquiv n M) := by
  let anc := (Fin M → Fin n → Fin 4) × (Fin n → Bool)
  let eProd := bellAncEquiv n M
  dsimp only [nonAdaptiveBellAlgorithm]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  have hext :
      extendChannel (Fin (Fintype.card anc)) (pauliChannelLin P)
        ((classicalDiagState n M μ).submatrix eProd eProd) =
      (extendChannel anc (pauliChannelLin P) (classicalDiagState n M μ)).submatrix eProd eProd := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    rw [extendChannel_apply, Matrix.submatrix_apply, extendChannel_apply]
    rfl
  have hstep :
      QuantumChannel.apply
        { krausCount := (bellWriteResetChannel n M ⟨t, ht⟩).krausCount
          kraus := fun r => ((bellWriteResetChannel n M ⟨t, ht⟩).kraus r).submatrix eProd eProd
          tracePreserving := by
            ext p q
            have htp := congr_fun (congr_fun (bellWriteResetChannel n M ⟨t, ht⟩).tracePreserving
              (eProd p)) (eProd q)
            rw [Matrix.sum_apply, Matrix.one_apply]
            rw [Matrix.sum_apply, Matrix.one_apply] at htp
            have heq : (∑ r : Fin (bellWriteResetChannel n M ⟨t, ht⟩).krausCount,
                (((bellWriteResetChannel n M ⟨t, ht⟩).kraus r).submatrix eProd eProd)ᴴ *
                  ((bellWriteResetChannel n M ⟨t, ht⟩).kraus r).submatrix eProd eProd) p q =
                (∑ r : Fin (bellWriteResetChannel n M ⟨t, ht⟩).krausCount,
                  ((bellWriteResetChannel n M ⟨t, ht⟩).kraus r)ᴴ *
                    (bellWriteResetChannel n M ⟨t, ht⟩).kraus r) (eProd p) (eProd q) := by
              simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.submatrix_apply]
              exact Finset.sum_congr rfl fun r _ => Fintype.sum_equiv eProd _ _ fun _ => rfl
            rw [← Matrix.sum_apply, heq, Matrix.sum_apply, htp]
            simp only [eProd.injective.eq_iff] }
        (extendChannel (Fin (Fintype.card anc)) (pauliChannelLin P)
          ((classicalDiagState n M μ).submatrix eProd eProd)) =
      ((bellWriteResetChannel n M ⟨t, ht⟩).apply
        (extendChannel anc (pauliChannelLin P) (classicalDiagState n M μ))).submatrix
        eProd eProd := by
    rw [hext]
    ext p q
    rw [QuantumChannel.apply_eq_sum, QuantumChannel.apply_eq_sum]
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun r _ => Fintype.sum_equiv eProd _ _ fun y => ?_
    congr 1; exact Fintype.sum_equiv eProd _ _ fun z => rfl
  exact hstep.trans (by rw [bellWriteReset_apply_pauli])

private lemma nonAdaptiveBellAlgorithm_stateAfter (n M : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M → Fin n → Fin 4) → PMF Ω) (P : PMF (Fin n → Fin 4)) :
    ∀ (t : ℕ) (ht : t ≤ M),
      (nonAdaptiveBellAlgorithm n M T).stateAfter P t ht =
        (classicalDiagState n M
          ((iid P t).map fun (u : Fin t → Fin n → Fin 4) (j : Fin M) =>
            if h : j.1 < t then u ⟨j.1, h⟩ else fun _ => 0)).submatrix
          (bellAncEquiv n M) (bellAncEquiv n M)
  | 0, ht => by
    rw [AdaptiveQuantumAlgorithm.stateAfter_zero]
    unfold nonAdaptiveBellAlgorithm
    simp only [Fin.val_zero, ↓reduceDIte, QuantumChannel.id_apply]
    congr 2; ext h; simp only [PMF.map_apply, PMF.pure_apply, tsum_fintype]
    have h0 : ∀ u : Fin 0 → Fin n → Fin 4,
        (fun j : Fin M => if h : j.1 < 0 then u ⟨j.1, h⟩ else fun _ => 0) = fun _ _ => 0 :=
      fun _ => by ext j k; simp
    simp only [h0, Finset.univ_unique, Finset.sum_singleton]
    by_cases hh : h = fun _ _ => 0
    · subst hh; simp [iid_apply]
    · simp [hh]
  | t + 1, ht => by
    have ih := nonAdaptiveBellAlgorithm_stateAfter n M T P t (Nat.le_of_succ_le ht)
    rw [AdaptiveQuantumAlgorithm.stateAfter_succ, ih]
    refine (nonAdaptiveBellAlgorithm_step_classicalDiag n M T P _ t ht).trans ?_
    congr 2; ext h; rw [PMF.bind_map]
    simp only [PMF.bind_apply, PMF.map_apply, Function.comp_apply, tsum_fintype, Finset.mul_sum]
    let eSnoc : (Fin t → Fin n → Fin 4) × (Fin n → Fin 4) ≃ (Fin (t + 1) → Fin n → Fin 4) :=
      { toFun := fun ⟨u, a⟩ => Fin.snoc u a
        invFun := fun w => (Fin.init w, w (Fin.last t))
        left_inv := fun ⟨u, a⟩ => by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun w => Fin.snoc_init_self w }
    rw [← Fintype.sum_prod_type']; symm
    refine Fintype.sum_equiv eSnoc.symm _ _ fun w => ?_
    have hiid : iid P (t + 1) w = iid P t (Fin.init w) * P (w (Fin.last t)) := by
      rw [iid_apply, iid_apply, Fin.prod_univ_castSucc]; rfl
    have hupd :
        (fun j : Fin M => if hlt : j.1 < t + 1 then w ⟨j.1, hlt⟩ else fun _ => 0) =
        Function.update
          (fun j : Fin M => if hlt : j.1 < t then Fin.init w ⟨j.1, hlt⟩ else fun _ => 0)
          ⟨t, ht⟩ (w (Fin.last t)) := by
      ext j k
      by_cases hj : j = ⟨t, ht⟩
      · subst hj; simp [Fin.last]
      · rw [Function.update_of_ne hj]
        have hjval : j.1 ≠ t := fun heq => hj (Fin.ext heq)
        by_cases hlt : j.1 < t
        · simp only [Nat.lt_succ_of_lt hlt, hlt, ↓reduceDIte]; rfl
        · have hnot : ¬ j.1 < t + 1 := by omega
          simp only [hnot, hlt, ↓reduceDIte]
    rw [hiid, hupd]; simp [eSnoc, mul_ite]

private lemma densityProb_nonAdaptiveBell_classicalDiag (n M : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M → Fin n → Fin 4) → PMF Ω) (μ : PMF (Fin M → Fin n → Fin 4)) (ω : Ω) :
    ENNReal.ofReal
        ((nonAdaptiveBellAlgorithm n M T).meas.densityProb
          ((classicalDiagState n M μ).submatrix (bellAncEquiv n M) (bellAncEquiv n M)) ω) =
      (μ.bind T) ω := by
  let anc := (Fin M → Fin n → Fin 4) × (Fin n → Bool)
  let e : Fin (Fintype.card anc) ≃ anc := (Fintype.equivFin anc).symm
  let eProd := bellAncEquiv n M
  simp only [POVM.densityProb]
  dsimp only [nonAdaptiveBellAlgorithm]
  have htr : ((Matrix.diagonal fun p : Fin (Fintype.card anc) × (Fin n → Bool) =>
      ((T (e p.1).1 ω).toReal : ℂ)) *
      (classicalDiagState n M μ).submatrix eProd eProd).trace =
      ∑ v : Fin M → Fin n → Fin 4, ((μ v).toReal : ℂ) * ((T v ω).toReal : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.submatrix_apply,
      classicalDiagState, Matrix.of_apply, ↓reduceIte]
    have hre : (∑ p : Fin (Fintype.card anc) × (Fin n → Bool),
        ((T (e p.1).1 ω).toReal : ℂ) *
          (((μ (eProd p).1.1).toReal : ℂ) *
            pureState (maxEntangled (Fin n → Bool)) ((eProd p).1.2, (eProd p).2)
              ((eProd p).1.2, (eProd p).2))) =
        ∑ p : anc × (Fin n → Bool), ((T p.1.1 ω).toReal : ℂ) *
          (((μ p.1.1).toReal : ℂ) *
            pureState (maxEntangled (Fin n → Bool)) (p.1.2, p.2) (p.1.2, p.2)) :=
      Fintype.sum_equiv eProd _ _ fun _ => rfl
    rw [hre, Fintype.sum_prod_type]
    have hre2 : (∑ p₁ : anc, ∑ b : Fin n → Bool,
        ((T p₁.1 ω).toReal : ℂ) * (((μ p₁.1).toReal : ℂ) *
          pureState (maxEntangled (Fin n → Bool)) (p₁.2, b) (p₁.2, b))) =
        ∑ v : Fin M → Fin n → Fin 4, ∑ ab : (Fin n → Bool) × (Fin n → Bool),
          ((T v ω).toReal : ℂ) * (((μ v).toReal : ℂ) *
            pureState (maxEntangled (Fin n → Bool)) ab ab) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => by
        dsimp only
        rw [Fintype.sum_prod_type]
    rw [hre2]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hpull : (∑ ab : (Fin n → Bool) × (Fin n → Bool),
        ((T v ω).toReal : ℂ) * (((μ v).toReal : ℂ) *
          pureState (maxEntangled (Fin n → Bool)) ab ab)) =
        ((μ v).toReal : ℂ) * ((T v ω).toReal : ℂ) *
          (pureState (maxEntangled (Fin n → Bool))).trace := by
      simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, trace_pureState, norm_maxEntangled]; norm_num
  have htr_re :
      ((Matrix.diagonal fun p : Fin (Fintype.card anc) × (Fin n → Bool) =>
        ((T (e p.1).1 ω).toReal : ℂ)) *
        (classicalDiagState n M μ).submatrix eProd eProd).trace.re =
      ∑ v : Fin M → Fin n → Fin 4, (μ v).toReal * (T v ω).toReal := by
    rw [htr, Complex.re_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  trans ENNReal.ofReal (∑ v : Fin M → Fin n → Fin 4, (μ v).toReal * (T v ω).toReal)
  · exact congrArg ENNReal.ofReal htr_re
  · rw [PMF.bind_apply, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun v _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (μ.apply_ne_top v), ENNReal.ofReal_toReal ((T v).apply_ne_top ω)]

/-- The non-adaptive `M`-query Bell-measurement algorithm `nonAdaptiveBellAlgorithm n M T`
produces the exact distribution `(iid P M).bind T` on every Pauli channel `P`. -/
theorem nonAdaptiveBellAlgorithm_outputDist (n M : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M → Fin n → Fin 4) → PMF Ω) (P : PMF (Fin n → Fin 4)) :
    (nonAdaptiveBellAlgorithm n M T).outputDist P = (iid P M).bind T := by
  have hst := nonAdaptiveBellAlgorithm_stateAfter n M T P M le_rfl
  have hmap : ((iid P M).map fun (u : Fin M → Fin n → Fin 4) (j : Fin M) =>
      if h : j.1 < M then u ⟨j.1, h⟩ else fun _ => 0) = iid P M := by
    have hid : (fun (u : Fin M → Fin n → Fin 4) (j : Fin M) =>
        if h : j.1 < M then u ⟨j.1, h⟩ else fun _ => 0) = id := by ext u j k; simp [j.2]
    rw [hid, PMF.map_id]
  rw [hmap] at hst
  ext ω
  rw [AdaptiveQuantumAlgorithm.outputDist_apply, AdaptiveQuantumAlgorithm.finalState_eq, hst]
  exact densityProb_nonAdaptiveBell_classicalDiag n M T (iid P M) ω

private lemma extendChannel_pauliChannel_pure {n : ℕ} (κ : Type*) [Fintype κ] [DecidableEq κ]
    (a : Fin n → Fin 4) (χ : Matrix (κ × (Fin n → Bool)) (κ × (Fin n → Bool)) ℂ) :
    extendChannel κ (pauliChannelLin (PMF.pure a)) χ =
      ((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n a) * χ * ((1 : Matrix κ κ ℂ) ⊗ₖ nPauliOp n a)ᴴ := by
  rw [extendChannel_pauliChannel, Finset.sum_eq_single a]
  · simp
  · intro i _ hi; simp [hi]
  · simp

private lemma nonAdaptiveBellAlgorithm_trajStateAt (n M : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M → Fin n → Fin 4) → PMF Ω) (v : Fin M → Fin n → Fin 4) :
    ∀ (t : ℕ) (ht : t ≤ M),
      trajStateAt (nonAdaptiveBellAlgorithm n M T) v t ht =
        (classicalDiagState n M
          (PMF.pure fun j : Fin M => if j.1 < t then v j else fun _ => 0)).submatrix
          (bellAncEquiv n M) (bellAncEquiv n M)
  | 0, _ => by
    unfold trajStateAt nonAdaptiveBellAlgorithm
    simp only [Fin.val_zero, ↓reduceDIte, QuantumChannel.id_apply, Nat.not_lt_zero, ↓reduceIte]
  | t + 1, ht => by
    have ih := nonAdaptiveBellAlgorithm_trajStateAt n M T v t (Nat.le_of_succ_le ht)
    unfold trajStateAt
    rw [ih]
    have hext := extendChannel_pauliChannel_pure
      (Fin (nonAdaptiveBellAlgorithm n M T).ancillaDim) (v ⟨t, ht⟩)
      ((classicalDiagState n M
        (PMF.pure fun j : Fin M => if j.1 < t then v j else fun _ => 0)).submatrix
        (bellAncEquiv n M) (bellAncEquiv n M))
    refine (congrArg ((nonAdaptiveBellAlgorithm n M T).step ⟨t + 1, Nat.succ_lt_succ ht⟩).apply
      hext.symm).trans ?_
    refine (nonAdaptiveBellAlgorithm_step_classicalDiag n M T (PMF.pure (v ⟨t, ht⟩)) _ t ht).trans
      ?_
    congr 2
    simp only [PMF.pure_bind, PMF.map, Function.comp_apply]
    congr 1; ext j k
    by_cases hj : j = ⟨t, ht⟩
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      have hjval : j.1 ≠ t := fun heq => hj (Fin.ext heq)
      by_cases hlt : j.1 < t
      · simp only [Nat.lt_succ_of_lt hlt, hlt, ↓reduceIte]
      · have hnot : ¬ j.1 < t + 1 := by omega
        simp only [hnot, hlt, ↓reduceIte]

/-- Along any deterministic Pauli error trajectory `v`, the classical post-processing kernel of
`nonAdaptiveBellAlgorithm n M T` equals `T v` pointwise. -/
theorem classicalPostProcess_nonAdaptiveBellAlgorithm (n M : ℕ) {Ω : Type*} [Fintype Ω]
    (T : (Fin M → Fin n → Fin 4) → PMF Ω) (v : Fin M → Fin n → Fin 4) :
    classicalPostProcess (nonAdaptiveBellAlgorithm n M T) v = T v := by
  have hst := nonAdaptiveBellAlgorithm_trajStateAt n M T v M le_rfl
  have hv : (fun j : Fin M => if j.1 < M then v j else fun _ => 0) = v := by
    ext j k; simp [j.2]
  rw [hv] at hst
  ext ω
  unfold classicalPostProcess
  rw [POVM.measureDensity_apply]
  have htr : trajState (nonAdaptiveBellAlgorithm n M T) v =
      (classicalDiagState n M (PMF.pure v)).submatrix (bellAncEquiv n M) (bellAncEquiv n M) := hst
  rw [htr]
  exact (densityProb_nonAdaptiveBell_classicalDiag n M T (PMF.pure v) ω).trans
    (by rw [PMF.pure_bind])

/-- The explicit 1-query Bell-measurement sampling algorithm (`main.tex:323-345`). -/
noncomputable def bellSamplingAlgorithm (n : ℕ) :
    AdaptiveQuantumAlgorithm n 1 (Fin n → Fin 4) :=
  nonAdaptiveBellAlgorithm n 1 fun v => PMF.pure (v 0)

theorem bellSamplingAlgorithm_outputDist (n : ℕ) (P : PMF (Fin n → Fin 4)) :
    (bellSamplingAlgorithm n).outputDist P = P := by
  unfold bellSamplingAlgorithm
  rw [nonAdaptiveBellAlgorithm_outputDist]
  ext i
  rw [PMF.bind_apply, tsum_fintype]
  let e : (Fin 1 → Fin n → Fin 4) ≃ (Fin n → Fin 4) := Equiv.funUnique (Fin 1) (Fin n → Fin 4)
  rw [Fintype.sum_equiv e _ (fun j => P j * PMF.pure j i) (fun v => by simp [e, iid_apply])]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · simp

/-! ### Theorem 1 (`theorem: main bisimulation`, `main.tex:192-199, 357-362`) -/

/-- **Theorem 1, Part 1 (`main.tex:195, 357-360`)**: The Pauli channel `𝒫` can be simulated using
a single sample `i ~ P` by applying the corresponding Pauli unitary `τ_i` to `ρ`. -/
theorem pauliChannel_simulated_by_pmf {n : ℕ} (P : PMF (Fin n → Fin 4))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ i : Fin n → Fin 4,
      ((P i).toReal : ℂ) • (QuantumChannel.ofUnitary (nPauliOp_mem_unitaryGroup n i)).apply ρ =
      pauliChannel P ρ := by
  rw [pauliChannel_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QuantumChannel.ofUnitary_apply]

/-- **Lemma 2 (`lemma: tight bound of sampling`, `main.tex:390-413`)**:
Obtaining `N` i.i.d. samples of an unknown `n`-qubit Pauli distribution `P` (with `n ≥ 1`)
requires at least `N` queries for any adaptive quantum algorithm, and is achieved by exactly
`N` queries via the non-adaptive Bell-measurement strategy. -/
theorem tight_bounds_of_sampling {n N : ℕ} (hn : 1 ≤ n) :
    (∃ alg : AdaptiveQuantumAlgorithm n N (Fin N → Fin n → Fin 4),
      ∀ P : PMF (Fin n → Fin 4), alg.outputDist P = iid P N) ∧
    (∀ (M : ℕ) (alg : AdaptiveQuantumAlgorithm n M (Fin N → Fin n → Fin 4)),
      (∀ P : PMF (Fin n → Fin 4), alg.outputDist P = iid P N) → N ≤ M) := by
  constructor
  · refine ⟨nonAdaptiveBellAlgorithm n N PMF.pure, fun P => ?_⟩
    rw [nonAdaptiveBellAlgorithm_outputDist, PMF.bind_pure]
  · intro M alg hsample
    let i₀ : Fin n → Fin 4 := fun _ => 0
    let i₁ : Fin n → Fin 4 := fun _ => 1
    have hne : i₀ ≠ i₁ := by
      intro h
      have := congr_fun h ⟨0, hn⟩
      simp [i₀, i₁] at this
    let T := classicalPostProcess alg
    let Q : Polynomial ℝ :=
      ∑ v : Fin M → Fin n → Fin 4,
        if ∀ j : Fin M, v j = i₀ ∨ v j = i₁ then
          Polynomial.C ((T v (fun _ => i₀)).toReal) *
            ∏ j : Fin M, if v j = i₀ then Polynomial.X else (1 - Polynomial.X)
        else 0
    have hQdeg : Q.natDegree ≤ M := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le M, fun v _ => ?_⟩
      dsimp only [Function.comp_apply]
      split_ifs
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc ∑ j : Fin M,
              (if v j = i₀ then (Polynomial.X : Polynomial ℝ) else 1 - Polynomial.X).natDegree
            ≤ ∑ _j : Fin M, 1 := Finset.sum_le_sum fun j _ => by
              split_ifs
              · simp
              · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
          _ = M := by simp
      · simp
    have hagree : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        Q.eval t = (Polynomial.X ^ N : Polynomial ℝ).eval t := by
      intro t ht
      let P : PMF (Fin n → Fin 4) :=
        PMF.ofFintype (fun i => if i = i₀ then ENNReal.ofReal t
          else if i = i₁ then ENNReal.ofReal (1 - t) else 0) (by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hrest : ∑ i ∈ Finset.univ.erase i₀,
              (if i = i₀ then ENNReal.ofReal t else if i = i₁ then ENNReal.ofReal (1 - t) else 0) =
              ∑ i ∈ Finset.univ.erase i₀, if i = i₁ then ENNReal.ofReal (1 - t) else 0 :=
            Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [hrest, Finset.sum_ite_eq']
          simp only [Finset.mem_erase, ne_eq, hne.symm, not_false_eq_true, Finset.mem_univ,
            and_self, ↓reduceIte]
          rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2), add_sub_cancel, ENNReal.ofReal_one])
      have hPi₀ : (P i₀).toReal = t := by
        simp [P, ENNReal.toReal_ofReal ht.1]
      have hPi₁ : (P i₁).toReal = 1 - t := by
        simp [P, hne.symm, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
      have hPother : ∀ i, i ≠ i₀ → i ≠ i₁ → (P i).toReal = 0 := fun i h0 h1 => by
        simp [P, h0, h1]
      have heq := congr_arg (fun μ => (μ (fun _ => i₀)).toReal)
        ((outputDist_eq_iid_bind alg P).symm.trans (hsample P))
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun v _ => ENNReal.mul_ne_top ((iid P M).apply_ne_top v)
          ((T v).apply_ne_top _))] at heq
      have hrhs : ((iid P N) (fun _ => i₀)).toReal = t ^ N := by
        rw [iid_apply, ENNReal.toReal_prod]
        simp [hPi₀]
      rw [hrhs] at heq
      rw [Polynomial.eval_pow, Polynomial.eval_X, ← heq]
      have heval : Q.eval t = Polynomial.evalRingHom t Q := rfl
      rw [heval]
      simp only [Q, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ENNReal.toReal_mul, iid_apply, ENNReal.toReal_prod]
      split_ifs with hv
      · simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_prod]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rcases hv j with h0 | h1
        · rw [h0]
          simp [hPi₀]
        · rw [h1]
          simp [hne.symm, hPi₁]
      · simp only [map_zero]
        push Not at hv
        obtain ⟨j, hj0, hj1⟩ := hv
        have hzero : (∏ k : Fin M, (P (v k)).toReal) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (hPother (v j) hj0 hj1)
        rw [hzero, zero_mul]
    have hpoly : Q = Polynomial.X ^ N := by
      by_contra hne_poly
      have hsub : Q - Polynomial.X ^ N ≠ 0 := sub_ne_zero.mpr hne_poly
      have hinf : ((Q - Polynomial.X ^ N).roots.toFinset : Set ℝ).Infinite := by
        refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (1 : ℝ) / (k + 1)) ?_ ?_
        · intro a b hab
          have ha : (a : ℝ) + 1 ≠ 0 := by positivity
          have hb : (b : ℝ) + 1 ≠ 0 := by positivity
          have heq : (a : ℝ) + 1 = (b : ℝ) + 1 := by
            have := congr_arg Inv.inv hab
            simpa [one_div] using this
          exact_mod_cast add_right_cancel heq
        · intro k
          have ht : (1 : ℝ) / (k + 1) ∈ Set.Icc (0 : ℝ) 1 := by
            constructor
            · positivity
            · rw [div_le_one (by positivity)]
              linarith
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub,
            Polynomial.IsRoot, Polynomial.eval_sub, hagree _ ht, sub_self]
      exact hinf (Finset.finite_toSet _)
    have hN : (Polynomial.X ^ N : Polynomial ℝ).natDegree = N := Polynomial.natDegree_X_pow N
    rw [← hN, ← hpoly]
    exact hQdeg

/-- **No-cloning obstruction for universal density-matrix cloning** (`main.tex:399-413`),
instantiating `Cslib.Quantum.not_exists_kraus_clone` on the `n`-qubit Pauli index space (`n ≥
  1`). -/
theorem not_exists_pauli_state_cloner {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ¬ ∃ K : Fin r → Matrix ((Fin n → Fin 4) × (Fin n → Fin 4)) (Fin n → Fin 4) ℂ,
      (∑ j : Fin r, (K j)ᴴ * K j = 1) ∧
      ∀ ρ : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ,
        IsDensityMatrix ρ → ∑ j : Fin r, K j * ρ * (K j)ᴴ = ρ ⊗ₖ ρ := by
  have hnt : Nontrivial (Fin n → Fin 4) :=
    ⟨⟨fun _ => 0, fun _ => 1, fun h => by
      have := congr_fun h ⟨0, hn⟩; simp at this⟩⟩
  exact not_exists_kraus_clone Finset.univ

/-- **Theorem 1, Part 2 (`theorem: main bisimulation`, `main.tex:196, 362`)**:
For `n ≥ 1`, obtaining one sample from `P` is achieved by `1` query to `𝒫` and cannot be
achieved by `0` queries. -/
theorem bisimulation_one_sample_one_query {n : ℕ} (hn : 1 ≤ n) :
    (∀ P : PMF (Fin n → Fin 4), (bellSamplingAlgorithm n).outputDist P = P) ∧
    (¬ ∃ alg : AdaptiveQuantumAlgorithm n 0 (Fin n → Fin 4),
      ∀ P : PMF (Fin n → Fin 4), alg.outputDist P = P) := by
  refine ⟨bellSamplingAlgorithm_outputDist n, ?_⟩
  rintro ⟨alg, halg⟩
  let i₀ : Fin n → Fin 4 := fun _ => 0
  let i₁ : Fin n → Fin 4 := fun _ => 1
  have hne : i₀ ≠ i₁ := fun h => by
    have := congr_fun h ⟨0, hn⟩; simp [i₀, i₁] at this
  have hconst : alg.outputDist (PMF.pure i₀) = alg.outputDist (PMF.pure i₁) := by
    rw [outputDist_eq_iid_bind, outputDist_eq_iid_bind]
    have h0 : iid (PMF.pure i₀) 0 = iid (PMF.pure i₁) 0 := by
      ext v; simp [iid_apply]
    rw [h0]
  rw [halg (PMF.pure i₀), halg (PMF.pure i₁)] at hconst
  have := congr_fun (congr_arg DFunLike.coe hconst) i₀
  simp [hne] at this

/-! ### Theorem 2 (`theorem: adaptivity is not useful`, `main.tex:204-207, 416-420`) -/

/-- **Theorem 2 (`theorem: adaptivity is not useful`, `main.tex:204-207`)**:
For every `M`-query adaptive quantum algorithm `alg` querying an `n`-qubit Pauli channel `𝒫`,
there exists a non-adaptive `M`-query Bell-measurement algorithm (`nonAdaptiveBellAlgorithm`)
producing the exact same output distribution on every Pauli channel `P`. -/
theorem adaptivity_not_helpful {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) :
    ∃ T : (Fin M → Fin n → Fin 4) → PMF Ω,
      ∀ P : PMF (Fin n → Fin 4),
        (nonAdaptiveBellAlgorithm n M T).outputDist P = alg.outputDist P := by
  refine ⟨classicalPostProcess alg, fun P => ?_⟩
  rw [nonAdaptiveBellAlgorithm_outputDist, outputDist_eq_iid_bind]

/-- Equivalence between `M`-query adaptive Pauli channel learning and `M`-sample classical
distribution learning (`main.tex:202-207`). -/
theorem exists_pauliLearner_iff_exists_classicalLearner {n M : ℕ}
    (p : ℝ≥0∞) (ε δ : ℝ) :
    (∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n M Ω)
        (decode : Ω → PMF (Fin n → Fin 4)), IsPauliLearner alg decode p ε δ) ↔
    (∃ L : (Fin M → Fin n → Fin 4) → PMF (PMF (Fin n → Fin 4)),
      (∀ v, (L v).support.Finite) ∧ IsClassicalLearner L p ε δ) := by
  constructor
  · rintro ⟨Ω, _, alg, decode, hL⟩
    rw [isPauliLearner_iff] at hL
    let L : (Fin M → Fin n → Fin 4) → PMF (PMF (Fin n → Fin 4)) :=
      fun v => (classicalPostProcess alg v).map decode
    refine ⟨L, fun v => ?_, (isClassicalLearner_iff L p ε δ).mpr fun P => ?_⟩
    · have hfin : (Set.range decode).Finite := Set.finite_range decode
      refine hfin.subset ?_
      intro q hq
      rw [PMF.mem_support_iff, PMF.map_apply] at hq
      by_contra hnot
      apply hq
      rw [tsum_eq_zero_iff]
      intro ω
      simp [show q ≠ decode ω from fun h => hnot ⟨ω, h.symm⟩]
    · have hbind : (iid P M).bind L = (alg.outputDist P).map decode := by
        rw [outputDist_eq_iid_bind, PMF.map_bind]
      rw [hbind, PMF.toOuterMeasure_map_apply]
      exact hL P
  · rintro ⟨L, hfin, hL⟩
    rw [isClassicalLearner_iff] at hL
    have hunion : (⋃ v : Fin M → Fin n → Fin 4, (L v).support).Finite :=
      Set.finite_iUnion hfin
    let Ω : Type := hunion.toFinset
    let decode : Ω → PMF (Fin n → Fin 4) := Subtype.val
    let T : (Fin M → Fin n → Fin 4) → PMF Ω := fun v =>
      PMF.ofFintype (fun ω : Ω => L v ω.1) (by
        have hts : ∑' q : PMF (Fin n → Fin 4), L v q = 1 := (L v).tsum_coe
        rw [← hts]
        symm
        rw [tsum_eq_sum (s := hunion.toFinset) (fun q hq => by
          by_contra hnz
          apply hq
          rw [Set.Finite.mem_toFinset]
          exact Set.mem_iUnion.mpr ⟨v, hnz⟩)]
        exact (Finset.sum_attach hunion.toFinset (fun q => L v q)).symm)
    refine ⟨Ω, inferInstance, nonAdaptiveBellAlgorithm n M T, decode,
      (isPauliLearner_iff _ _ _ _ _).mpr fun P => ?_⟩
    rw [nonAdaptiveBellAlgorithm_outputDist]
    have hmap : ((iid P M).bind T).map decode = (iid P M).bind L := by
      rw [PMF.map_bind]
      congr 1; funext v
      ext q
      rw [PMF.map_apply, tsum_fintype]
      by_cases hq : q ∈ hunion.toFinset
      · rw [Finset.sum_eq_single ⟨q, hq⟩]
        · simp [T, decode]
        · intro ω _ hne
          simp [show q ≠ decode ω from fun h => hne (Subtype.ext h.symm)]
        · simp
      · have hzero : L v q = 0 := by
          by_contra hnz
          exact hq (hunion.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨v, hnz⟩))
        rw [hzero]
        refine Finset.sum_eq_zero fun ω _ => ?_
        simp [show q ≠ decode ω from fun h => hq (h ▸ ω.2)]
    have hmeas : (((iid P M).bind T).toOuterMeasure {ω | ε < lpDist p (decode ω) P}) =
        (((iid P M).bind L).toOuterMeasure {Phat | ε < lpDist p Phat P}) := by
      rw [← hmap, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmeas]
    exact hL P

/-- Equivalence between `M`-query adaptive Pauli white-noise testing and `M`-sample classical
`ℓ_p` uniformity testing (`main.tex:226-233, 510-512`). -/
theorem exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester {n M : ℕ}
    (p : ℝ≥0∞) (ε : ℝ) :
    (∃ alg : AdaptiveQuantumAlgorithm n M Bool, IsPauliWhiteNoiseTester alg p ε) ↔
    (∃ T : (Fin M → Fin n → Fin 4) → PMF Bool, IsLpUniformityTester T p ε) := by
  constructor
  · rintro ⟨alg, h⟩
    rw [isPauliWhiteNoiseTester_iff] at h
    refine ⟨classicalPostProcess alg, (isLpUniformityTester_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · simpa [outputDist_eq_iid_bind] using h.1
    · intro P hP
      simpa [outputDist_eq_iid_bind] using h.2 P hP
  · rintro ⟨T, h⟩
    rw [isLpUniformityTester_iff] at h
    refine ⟨nonAdaptiveBellAlgorithm n M T, (isPauliWhiteNoiseTester_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · simpa [nonAdaptiveBellAlgorithm_outputDist] using h.1
    · intro P hP
      simpa [nonAdaptiveBellAlgorithm_outputDist] using h.2 P hP

end Papers.arxiv_2403_09033
