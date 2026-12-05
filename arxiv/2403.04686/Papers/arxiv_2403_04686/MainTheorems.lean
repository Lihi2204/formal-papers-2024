module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Alternative Method for
   Estimating Betti Numbers", arXiv:2403.04686, https://arxiv.org/abs/2403.04686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04686.AlgorithmState
public import Papers.arxiv_2403_04686.AmplitudeEstimation
public import Papers.arxiv_2403_04686.BlockEncoding
public import Papers.arxiv_2403_04686.LinearSystemPerturbation
public import Papers.arxiv_2403_04686.SimplicialHodge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results: Quantum Estimation of Betti Numbers and Normalized Betti Numbers

This module combines the simplicial Hodge theorem (`SimplicialHodge`), unitary block encodings
(`BlockEncoding`, Lemmas 1 and 3), Hadamard-test BHMT quantum amplitude estimation
(`AmplitudeEstimation`, Lemma 2), linear-system perturbation bounds (`LinearSystemPerturbation`,
Theorem 1), and quantum state evolution (`AlgorithmState`, Eqs. (7)–(14)) to prove the two main
theorems of Nhat A. Nghiem's *Alternative Method for Estimating Betti Numbers*
(`arXiv:2403.04686`):

* **Theorem 2** (`thm_betti_estimation` and general observable version
  `thm_betti_estimation_general`, formalizing `\label{thm: thm}`, `main.tex:231–238`):
  estimates the `k`-th Betti number `β_k(σ)` of the Vietoris–Rips complex `σ` of `n` points at
  scale `d` up to multiplicative accuracy `ε` with quantum measurement probability at least
  `64 / π⁴` (`> 0.65`) and time complexity
  `O((n k + κ n) * C_{k,n} / (ε * β_k))`.
* **Theorem 3** (`thm_normalized_betti_estimation` and `thm_normalized_betti_estimation_general`,
  formalizing `Estimating k-th Normalized Betti number`, `main.tex:289–292`):
  estimates the normalized `k`-th Betti number `β_k(σ) / |S_k|` up to additive accuracy `δ` with
  quantum measurement probability at least `64 / π⁴` and time complexity
  `O((n k + κ n) * C_{k,n} / (δ * |S_k|))`.
* **Unconditional Non-Degenerate Joint Witnesses** (`unitSquare_betti_nonvacuity`,
  `unitSquare_normalized_betti_nonvacuity`): instantiate both main theorems unconditionally on the
  unit-square Vietoris–Rips complex `C_4` in `ℝ²` (`n = 4, k = 1, C_{1,4} = 6, |S_1| = 4, β_1 = 1`).
-/

public section

namespace Papers.arxiv_2403_04686

open Matrix Finset
open scoped Kronecker ComplexOrder

/-! ### Explicit Observable Block Encoding and Joint Product Measurement -/

/-- The Hermitian observable `(|p₀⟩⟨p₀| ⊗ I_A) ⊗ diag(c₀, c₁)` on `(P × AllKSubsets n k) × Bool`. -/
noncomputable def bettiObservable (n k : ℕ) {P : Type*} [DecidableEq P]
    (p₀ : P) (c₀ c₁ : ℝ) :
    Matrix ((P × AllKSubsets n k) × Bool) ((P × AllKSubsets n k) × Bool) ℂ :=
  (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
    (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)) ⊗ₖ diagTwoMatrix c₀ c₁

/-- `bettiObservable n k p₀ c₀ c₁` is Hermitian. -/
theorem bettiObservable_isHermitian (n k : ℕ) {P : Type*} [DecidableEq P]
    (p₀ : P) (c₀ c₁ : ℝ) :
    (bettiObservable n k p₀ c₀ c₁).IsHermitian := by
  unfold bettiObservable
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, (Cslib.Quantum.posSemidef_pureState _).isHermitian.eq,
    (diagTwoMatrix_isHermitian c₀ c₁).eq]

/-- Exact unitary block encoding of `bettiObservable n k p₀ c₀ c₁` constructed by applying Lemma 3
(`tensorBlockEncoding₂`) to `projectorBlockEncoding`, `identityBlockEncoding`, and
`diagTwoBlockEncoding`. -/
noncomputable def bettiObsBlockEncoding (n k : ℕ) {P : Type*} [DecidableEq P]
    (p₀ : P) (c₀ c₁ : ℝ) :
    Matrix (((Bool × Unit) × Bool) × ((P × AllKSubsets n k) × Bool))
      (((Bool × Unit) × Bool) × ((P × AllKSubsets n k) × Bool)) ℂ :=
  tensorBlockEncoding₂
    (tensorBlockEncoding₂ (projectorBlockEncoding P p₀) (identityBlockEncoding (AllKSubsets n k)))
    (diagTwoBlockEncoding c₀ c₁)

/-- `bettiObsBlockEncoding n k p₀ c₀ c₁` is an exact unitary block encoding of
`bettiObservable n k p₀ c₀ c₁` whenever `|c₀| ≤ 1` and `|c₁| ≤ 1`. -/
theorem isBlockEncoding_bettiObs (n k : ℕ) {P : Type*} [Fintype P] [DecidableEq P]
    (p₀ : P) {c₀ c₁ : ℝ} (h₀ : |c₀| ≤ 1) (h₁ : |c₁| ≤ 1) :
    IsBlockEncoding (bettiObsBlockEncoding n k p₀ c₀ c₁) ((false, ()), false)
      (bettiObservable n k p₀ c₀ c₁) :=
  isBlockEncoding_tensor₂
    (isBlockEncoding_tensor₂ (isBlockEncoding_projector P p₀)
      (isBlockEncoding_identity (AllKSubsets n k)))
    (isBlockEncoding_diagTwo h₀ h₁)

/-- Measurement probability on a product of two independent quantum states factorizes on product
events: `measureProb (prodState ψ₁ ψ₂) (S₁ ×ˢ S₂) = measureProb ψ₁ S₁ * measureProb ψ₂ S₂`. -/
theorem measureProb_prodState_product {ι₁ ι₂ : Type*}
    (ψ₁ : EuclideanSpace ℂ ι₁) (ψ₂ : EuclideanSpace ℂ ι₂)
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) :
    Cslib.Quantum.measureProb (Cslib.Quantum.prodState ψ₁ ψ₂) (S₁ ×ˢ S₂) =
      Cslib.Quantum.measureProb ψ₁ S₁ * Cslib.Quantum.measureProb ψ₂ S₂ := by
  simp only [Cslib.Quantum.measureProb, Finset.sum_product, Cslib.Quantum.prodState_apply,
    norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-! ### Classical Linear-System Post-Processing Estimators -/

/-- Classical post-processing estimator for `β_k(K)` solving the `2 × 2` linear system `A X₂ = Y₂`
(`main.tex:165–183`) from the two BHMT QAE measurement outcomes `(y₁, y₂)`. -/
noncomputable def bettiLinearEstimator (n k : ℕ) (M₁ M₂ : Matrix Bool Bool ℂ)
    (M : ℕ) (y₁ y₂ : ZMod M) : ℂ :=
  (Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ) (bettiSystemMatrix n k M₁ M₂))
    (WithLp.toLp 2 ![(rallEstimate M y₁ : ℂ), (rallEstimate M y₂ : ℂ)])).ofLp 0

/-- Classical post-processing estimator for the normalized Betti number `β_k(K) / |S_k|` solving
the rescaled `2 × 2` system `M_coeff Z₂ = Y₂` (`main.tex:273–288`) and multiplying the first
coordinate by `C_{k,n} / |S_k|`. -/
noncomputable def normalizedBettiLinearEstimator {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) (M₁ M₂ : Matrix Bool Bool ℂ)
    (M : ℕ) (y₁ y₂ : ZMod M) : ℂ :=
  (((Nat.choose n (k + 1) : ℂ) / ((kSimplices K k).card : ℂ))) *
    (Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix M₁ M₂))
      (WithLp.toLp 2 ![(rallEstimate M y₁ : ℂ), (rallEstimate M y₂ : ℂ)])).ofLp 0

/-- Joint two-run BHMT QAE quantum state for estimating the two trace entries `(b₁, b₂)` of the
`2 × 2` linear system using observables `diag(a₀, a₁)` and `diag(b₀, b₁)`. -/
noncomputable def bettiJointQaeState {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ)
    (p₀ : P) (s₀ : AllKSubsets n k) (a₀ a₁ b₀ b₁ : ℝ) (M : ℕ) [NeZero M] :
    EuclideanSpace ℂ
      ((ZMod M × (Bool × (((Bool × Unit) × Bool) ×
        (AllKSubsets n k × ((P × AllKSubsets n k) × Bool))))) ×
       (ZMod M × (Bool × (((Bool × Unit) × Bool) ×
        (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)))))) :=
  Cslib.Quantum.prodState
    (rallQaeState (bettiObsBlockEncoding n k p₀ a₀ a₁) (purificationUnitary K k U_PE s₀)
      ((false, ()), false) s₀ ((p₀, s₀), false) M)
    (rallQaeState (bettiObsBlockEncoding n k p₀ b₀ b₁) (purificationUnitary K k U_PE s₀)
      ((false, ()), false) s₀ ((p₀, s₀), false) M)

/-- Helper: when `k + 1 ≤ n`, `AllKSubsets n k` is nonempty (there is at least one candidate
`k`-simplex). -/
theorem nonempty_allKSubsets_of_le {n k : ℕ} (hkn : k + 1 ≤ n) :
    Nonempty (AllKSubsets n k) := by
  have hpos : 0 < (allKSubsets n k).card := by
    rw [card_allKSubsets]
    exact Nat.choose_pos hkn
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨s, hs⟩⟩

/-! ### Theorem 2 (`thm: thm`, `main.tex:231–238`): Estimating the `k`-th Betti Number -/

/-- **General Observable Form of Theorem 2** (`\label{thm: thm}`, `main.tex:231–238`):
Given `n` points `pts : Fin n → X` at length scale `d` with Vietoris–Rips complex
`σ = vietorisRipsComplex pts d`, `k + 1 ≤ n`, `β_k(σ) > 0`, target multiplicative accuracy
`0 < ε ≤ 1`, any exact zero-eigenvalue-resolving phase estimation unitary `U_PE` for `Δ_k`,
any two real diagonal contractions `M₁ = diag(a₀, a₁)`, `M₂ = diag(b₀, b₁)` with invertible
`M_coeff = coeffMatrix M₁ M₂` (`1 ≤ ‖M_coeff⁻¹‖`), and LGZ subroutine cost bound
`T_obs + T_ρ ≤ C_lgz * (n * k + κ * n)` (where `κ = hodgeConditionNumber σ k`),
running two independent BHMT QAE circuits and solving Eq. (14) estimates `β_k(σ)` to multiplicative
accuracy `ε` with quantum measurement probability at least `64 / π⁴` (`> 0.65`) and total circuit
cost at most
`((8 π + 8) √2 * ‖M_coeff⁻¹‖ * C_lgz) * ((n * k + κ * n) * (C_{k,n} / (ε * β_k(σ))))`. -/
theorem thm_betti_estimation_general {X : Type*} [PseudoMetricSpace X] {n k : ℕ}
    (pts : Fin n → X) (d : ℝ)
    (hkn : k + 1 ≤ n) (s₀ : AllKSubsets n k)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE (vietorisRipsComplex pts d) k U_PE p₀)
    {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1)
    (hM_unit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (coeffMatrix (diagTwoMatrix a₀ a₁) (diagTwoMatrix b₀ b₁))))
    (hM_inv_ge : 1 ≤ ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (coeffMatrix (diagTwoMatrix a₀ a₁) (diagTwoMatrix b₀ b₁)))‖)
    {ε T_obs T_ρ C_lgz : ℝ}
    (hβ_pos : 0 < bettiNumber (vietorisRipsComplex pts d) k)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hTobs : 0 ≤ T_obs) (hTρ : 0 ≤ T_ρ)
    (hLGZ : T_obs + T_ρ ≤ C_lgz * ((n : ℝ) * (k : ℝ) +
      hodgeConditionNumber (vietorisRipsComplex pts d) k * (n : ℝ))) :
    let K := vietorisRipsComplex pts d
    let M₁ := diagTwoMatrix a₀ a₁
    let M₂ := diagTwoMatrix b₀ b₁
    let MinvNorm := ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix M₁ M₂))‖
    let Ckn : ℝ := (Nat.choose n (k + 1) : ℝ)
    let δ : ℝ := ε * (bettiNumber K k : ℝ) / (Real.sqrt 2 * Ckn * MinvNorm)
    let gridM : ℕ := rallGridSize δ
    have hδ_pos : 0 < δ :=
      div_pos (mul_pos hε (Nat.cast_pos.mpr hβ_pos))
        (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_pos.mpr (Nat.choose_pos hkn)))
          (lt_of_lt_of_le zero_lt_one hM_inv_ge))
    have : NeZero gridM := ⟨Nat.ne_of_gt (rallGridSize_pos hδ_pos)⟩
    (64 : ℝ) / Real.pi ^ 4 ≤
      Cslib.Quantum.measureProb
        (bettiJointQaeState K k U_PE p₀ s₀ a₀ a₁ b₀ b₁ gridM)
        (Finset.univ.filter fun p ↦
          ‖bettiLinearEstimator n k M₁ M₂ gridM p.1.1 p.2.1 - (bettiNumber K k : ℂ)‖ ≤
            ε * (bettiNumber K k : ℝ)) ∧
    2 * rallCircuitCost T_obs T_ρ gridM ≤
      ((8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm * C_lgz) *
        (((n : ℝ) * (k : ℝ) + hodgeConditionNumber K k * (n : ℝ)) *
          (Ckn / (ε * (bettiNumber K k : ℝ)))) := by
  intro K M₁ M₂ MinvNorm Ckn δ gridM hδ_pos hNeZ
  have hC_pos : 0 < Ckn := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hβr_pos : (0 : ℝ) < (bettiNumber K k : ℝ) := Nat.cast_pos.mpr hβ_pos
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmi_pos : 0 < MinvNorm := lt_of_lt_of_le zero_lt_one hM_inv_ge
  -- `δ ≤ 1` automatically because `β_k ≤ |S_k| ≤ C_{k,n}`, `ε ≤ 1`, `1 ≤ √2`, `1 ≤ MinvNorm`
  have hβ_le_C : (bettiNumber K k : ℝ) ≤ Ckn := by
    change (bettiNumber K k : ℝ) ≤ (Nat.choose n (k + 1) : ℝ)
    exact_mod_cast (bettiNumber_le_card_kSimplices K k).trans (card_kSimplices_le_choose K k)
  have hsq_ge : 1 ≤ Real.sqrt 2 := by
    rw [Real.one_le_sqrt]; norm_num
  have hδ_le_one : δ ≤ 1 := by
    rw [show δ = ε * (bettiNumber K k : ℝ) / (Real.sqrt 2 * Ckn * MinvNorm) from rfl,
      div_le_one (by positivity)]
    have h1 : ε * (bettiNumber K k : ℝ) ≤ Ckn := by nlinarith
    have h2 : Ckn ≤ Real.sqrt 2 * Ckn := by nlinarith
    have h3 : Real.sqrt 2 * Ckn ≤ Real.sqrt 2 * Ckn * MinvNorm := by
      have : 0 ≤ Real.sqrt 2 * Ckn := by positivity
      nlinarith
    linarith
  -- Apply Lemma 2 (`lemma_rall_hermitian`) to each of the two observables `M₁` and `M₂`
  have hUρ_unit := purificationUnitary_mem_unitaryGroup K k hPE.unitary s₀
  have hBE₁ := isBlockEncoding_bettiObs n k p₀ ha₀ ha₁
  have hBE₂ := isBlockEncoding_bettiObs n k p₀ hb₀ hb₁
  have hH₁ := bettiObservable_isHermitian n k p₀ a₀ a₁
  have hH₂ := bettiObservable_isHermitian n k p₀ b₀ b₁
  have ⟨hprob₁, hcost₁⟩ := lemma_rall_hermitian hBE₁ hH₁ hUρ_unit s₀ ((p₀, s₀), false)
    hδ_pos hδ_le_one hTobs hTρ
  have ⟨hprob₂, _⟩ := lemma_rall_hermitian hBE₂ hH₂ hUρ_unit s₀ ((p₀, s₀), false)
    hδ_pos hδ_le_one hTobs hTρ
  -- Connect the reduced density matrix in Lemma 2 to `rhoState K k U_PE p₀`
  have hρ_eq : Cslib.Quantum.partialTraceLeft
      (Cslib.Quantum.pureState ((purificationUnitary K k U_PE s₀).toEuclideanLin
        (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))))) = rhoState K k U_PE p₀ :=
    partialTraceLeft_pureState_purificationUnitary K k U_PE p₀ s₀
  -- Invertibility and inverse norm of `A = Ckn⁻¹ • M_coeff`
  have hA_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (bettiSystemMatrix n k M₁ M₂) =
      (((Ckn⁻¹ : ℝ) : ℂ)) • Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix M₁ M₂) :=
    toEuclideanCLM_bettiSystemMatrix n k M₁ M₂
  have ⟨hA_unit, hA_inv_norm⟩ := norm_inv_scaled_clm hM_unit hC_pos
  rw [← hA_eq] at hA_unit hA_inv_norm
  -- Prove Part 1: joint measurement probability `≥ 64 / π⁴`
  refine ⟨?_, ?_⟩
  · set S₁ := Finset.univ.filter fun p : ZMod gridM ×
        (Bool × (((Bool × Unit) × Bool) × (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)))) ↦
      ‖(rallEstimate gridM p.1 : ℂ) - (bettiObservable n k p₀ a₀ a₁ * rhoState K k U_PE p₀).trace‖ ≤
        δ
    set S₂ := Finset.univ.filter fun p : ZMod gridM ×
        (Bool × (((Bool × Unit) × Bool) × (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)))) ↦
      ‖(rallEstimate gridM p.1 : ℂ) - (bettiObservable n k p₀ b₀ b₁ * rhoState K k U_PE p₀).trace‖ ≤
        δ
    have hp1 : (8 : ℝ) / Real.pi ^ 2 ≤
        Cslib.Quantum.measureProb
          (rallQaeState (bettiObsBlockEncoding n k p₀ a₀ a₁) (purificationUnitary K k U_PE s₀)
            ((false, ()), false) s₀ ((p₀, s₀), false) gridM) S₁ := by
      simpa only [S₁, hρ_eq] using hprob₁
    have hp2 : (8 : ℝ) / Real.pi ^ 2 ≤
        Cslib.Quantum.measureProb
          (rallQaeState (bettiObsBlockEncoding n k p₀ b₀ b₁) (purificationUnitary K k U_PE s₀)
            ((false, ()), false) s₀ ((p₀, s₀), false) gridM) S₂ := by
      simpa only [S₂, hρ_eq] using hprob₂
    have hsub : S₁ ×ˢ S₂ ⊆ Finset.univ.filter fun p ↦
        ‖bettiLinearEstimator n k M₁ M₂ gridM p.1.1 p.2.1 - (bettiNumber K k : ℂ)‖ ≤
          ε * (bettiNumber K k : ℝ) := by
      intro ⟨p₁, p₂⟩ hp
      rw [Finset.mem_product] at hp
      have h1 : ‖(rallEstimate gridM p₁.1 : ℂ) -
          (bettiObservable n k p₀ a₀ a₁ * rhoState K k U_PE p₀).trace‖ ≤ δ :=
        (Finset.mem_filter.mp hp.1).2
      have h2 : ‖(rallEstimate gridM p₂.1 : ℂ) -
          (bettiObservable n k p₀ b₀ b₁ * rhoState K k U_PE p₀).trace‖ ≤ δ :=
        (Finset.mem_filter.mp hp.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (bettiSystemMatrix n k M₁ M₂)
      set X₁ : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![(bettiNumber K k : ℂ), nonSimplexZeroPhaseTrace K k U_PE p₀]
      set Y₁ : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![(bettiObservable n k p₀ a₀ a₁ * rhoState K k U_PE p₀).trace,
          (bettiObservable n k p₀ b₀ b₁ * rhoState K k U_PE p₀).trace]
      set Y₂ : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![(rallEstimate gridM p₁.1 : ℂ), (rallEstimate gridM p₂.1 : ℂ)]
      set X₂ : EuclideanSpace ℂ (Fin 2) := Ring.inverse A Y₂
      have hAX₁ : A X₁ = Y₁ := betti_linear_system_eq K k hPE M₁ M₂
      have hAX₂ : A X₂ = Y₂ := by
        change (A * Ring.inverse A) Y₂ = Y₂
        rw [Ring.mul_inverse_cancel A hA_unit]
        rfl
      have hA_inv_pos : 0 < ‖Ring.inverse A‖ := by rw [hA_inv_norm]; positivity
      have hδ_match : δ ≤ ε * (bettiNumber K k : ℝ) / (Real.sqrt 2 * ‖Ring.inverse A‖) := by
        rw [hA_inv_norm]
        exact le_of_eq (by simp only [δ]; ring)
      have hbound := betti_multiplicative_error_of_rhs_bound hA_unit hAX₁ hAX₂
        (le_of_lt hδ_pos) hA_inv_pos hδ_match h1 h2
      simpa only [bettiLinearEstimator, X₂, X₁, A, Y₂, Matrix.cons_val_zero] using hbound
    have h64 : (64 : ℝ) / Real.pi ^ 4 = ((8 : ℝ) / Real.pi ^ 2) * ((8 : ℝ) / Real.pi ^ 2) := by
      ring
    calc (64 : ℝ) / Real.pi ^ 4
        = ((8 : ℝ) / Real.pi ^ 2) * ((8 : ℝ) / Real.pi ^ 2) := h64
      _ ≤ Cslib.Quantum.measureProb
            (rallQaeState (bettiObsBlockEncoding n k p₀ a₀ a₁) (purificationUnitary K k U_PE s₀)
              ((false, ()), false) s₀ ((p₀, s₀), false) gridM) S₁ *
          Cslib.Quantum.measureProb
            (rallQaeState (bettiObsBlockEncoding n k p₀ b₀ b₁) (purificationUnitary K k U_PE s₀)
              ((false, ()), false) s₀ ((p₀, s₀), false) gridM) S₂ :=
            mul_le_mul hp1 hp2 (by positivity) (le_trans (by positivity) hp1)
      _ = Cslib.Quantum.measureProb (bettiJointQaeState K k U_PE p₀ s₀ a₀ a₁ b₀ b₁ gridM)
            (S₁ ×ˢ S₂) := (measureProb_prodState_product _ _ S₁ S₂).symm
      _ ≤ _ := Cslib.Quantum.measureProb_mono _ hsub
  -- Prove Part 2: total complexity `O((n k + κ n) * C_{k,n} / (ε * β_k))`
  · have hdiv_δ : (T_obs + T_ρ) / δ =
        Real.sqrt 2 * MinvNorm * (T_obs + T_ρ) * (Ckn / (ε * (bettiNumber K k : ℝ))) := by
      simp only [δ]
      field_simp [ne_of_gt hε, ne_of_gt hβr_pos, ne_of_gt hC_pos, ne_of_gt hsq_pos,
        ne_of_gt hmi_pos]
    have hconst_nn : 0 ≤ (8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm := by positivity
    have hfrac_nn : 0 ≤ Ckn / (ε * (bettiNumber K k : ℝ)) := by positivity
    calc 2 * rallCircuitCost T_obs T_ρ gridM
        ≤ 2 * ((4 * Real.pi + 4) * ((T_obs + T_ρ) / δ)) := by gcongr
      _ = (8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm *
            ((T_obs + T_ρ) * (Ckn / (ε * (bettiNumber K k : ℝ)))) := by
          rw [hdiv_δ]; ring
      _ ≤ (8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm *
            ((C_lgz * ((n : ℝ) * (k : ℝ) + hodgeConditionNumber K k * (n : ℝ))) *
              (Ckn / (ε * (bettiNumber K k : ℝ)))) := by
          gcongr
      _ = ((8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm * C_lgz) *
            (((n : ℝ) * (k : ℝ) + hodgeConditionNumber K k * (n : ℝ)) *
              (Ckn / (ε * (bettiNumber K k : ℝ)))) := by ring

/-- **Theorem 2** (`\label{thm: thm}`, `main.tex:231–238`, canonical observables `M₁ = |1⟩⟨1|` and
`M₂ = |0⟩⟨0|`):
Given `n` points `pts : Fin n → X` at length scale `d` with Vietoris–Rips complex
`σ = vietorisRipsComplex pts d`, `k + 1 ≤ n`, `β_k(σ) > 0`, `0 < ε ≤ 1`, an exact
zero-eigenvalue-resolving phase estimation unitary `U_PE` for `Δ_k`, and LGZ subroutine cost
`T_obs + T_ρ ≤ C_lgz * (n * k + κ * n)`, the `k`-th Betti number `β_k(σ)` is estimated to
multiplicative accuracy `ε` with quantum measurement probability at least `64 / π⁴` and total
time complexity at most
`((8 π + 8) √2 * C_lgz) * ((n * k + κ * n) * (C_{k,n} / (ε * β_k(σ))))`. -/
theorem thm_betti_estimation {X : Type*} [PseudoMetricSpace X] {n k : ℕ}
    (pts : Fin n → X) (d : ℝ)
    (hkn : k + 1 ≤ n) (s₀ : AllKSubsets n k)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE (vietorisRipsComplex pts d) k U_PE p₀)
    {ε T_obs T_ρ C_lgz : ℝ}
    (hβ_pos : 0 < bettiNumber (vietorisRipsComplex pts d) k)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hTobs : 0 ≤ T_obs) (hTρ : 0 ≤ T_ρ)
    (hLGZ : T_obs + T_ρ ≤ C_lgz * ((n : ℝ) * (k : ℝ) +
      hodgeConditionNumber (vietorisRipsComplex pts d) k * (n : ℝ))) :
    let K := vietorisRipsComplex pts d
    let Ckn : ℝ := (Nat.choose n (k + 1) : ℝ)
    let δ : ℝ := ε * (bettiNumber K k : ℝ) / (Real.sqrt 2 * Ckn)
    let gridM : ℕ := rallGridSize δ
    have hδ_pos : 0 < δ :=
      div_pos (mul_pos hε (Nat.cast_pos.mpr hβ_pos))
        (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_pos.mpr (Nat.choose_pos hkn)))
    have : NeZero gridM := ⟨Nat.ne_of_gt (rallGridSize_pos hδ_pos)⟩
    (64 : ℝ) / Real.pi ^ 4 ≤
      Cslib.Quantum.measureProb
        (bettiJointQaeState K k U_PE p₀ s₀ 0 1 1 0 gridM)
        (Finset.univ.filter fun p ↦
          ‖bettiLinearEstimator n k (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)
              gridM p.1.1 p.2.1 - (bettiNumber K k : ℂ)‖ ≤
            ε * (bettiNumber K k : ℝ)) ∧
    2 * rallCircuitCost T_obs T_ρ gridM ≤
      ((8 * Real.pi + 8) * Real.sqrt 2 * C_lgz) *
        (((n : ℝ) * (k : ℝ) + hodgeConditionNumber K k * (n : ℝ)) *
          (Ckn / (ε * (bettiNumber K k : ℝ)))) := by
  intro K Ckn δ gridM hδ_pos hNeZ
  have hM1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)) =
      1 := by
    rw [coeffMatrix_canonical_eq_one, map_one]
  have hM_unit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0))) := by
    rw [hM1]; exact isUnit_one
  have hMinv : ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)))‖ = 1 := by
    rw [hM1, Ring.inverse_one]
    exact norm_one
  have hgen := thm_betti_estimation_general pts d hkn s₀ hPE
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hM_unit (le_of_eq hMinv.symm) hβ_pos hε hε1 hTobs hTρ hLGZ
  have hgrid : rallGridSize (ε * (bettiNumber K k : ℝ) /
      (Real.sqrt 2 * Ckn *
        ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)))‖)) = gridM := by
    change rallGridSize (ε * (bettiNumber K k : ℝ) /
      (Real.sqrt 2 * Ckn *
        ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)))‖)) =
      rallGridSize (ε * (bettiNumber K k : ℝ) / (Real.sqrt 2 * Ckn))
    rw [hMinv, mul_one]
  have : NeZero (rallGridSize (ε * (bettiNumber K k : ℝ) /
      (Real.sqrt 2 * Ckn *
        ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)))‖))) :=
    hgrid.symm ▸ hNeZ
  have hprob : ∀ {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂], M₁ = M₂ →
      ((64 : ℝ) / Real.pi ^ 4 ≤
        Cslib.Quantum.measureProb
          (bettiJointQaeState K k U_PE p₀ s₀ 0 1 1 0 M₁)
          (Finset.univ.filter fun p ↦
            ‖bettiLinearEstimator n k (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)
                M₁ p.1.1 p.2.1 - (bettiNumber K k : ℂ)‖ ≤
              ε * (bettiNumber K k : ℝ))) →
      ((64 : ℝ) / Real.pi ^ 4 ≤
        Cslib.Quantum.measureProb
          (bettiJointQaeState K k U_PE p₀ s₀ 0 1 1 0 M₂)
          (Finset.univ.filter fun p ↦
            ‖bettiLinearEstimator n k (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)
                M₂ p.1.1 p.2.1 - (bettiNumber K k : ℂ)‖ ≤
              ε * (bettiNumber K k : ℝ))) := by
    rintro M₁ M₂ h₁ h₂ rfl
    exact fun h ↦ by convert h
  refine ⟨hprob hgrid hgen.1, ?_⟩
  simpa only [hgrid, hMinv, mul_one] using hgen.2

/-! ### Theorem 3 (`main.tex:289–292`): Estimating the `k`-th Normalized Betti Number -/

/-- **General Observable Form of Theorem 3** (`Estimating k-th Normalized Betti number`,
`main.tex:289–292`):
Given the same setting as Theorem 2 with `|S_k| > 0` and target additive accuracy `0 < δ ≤ 1`,
solving the rescaled linear system (`main.tex:273–287`) with trace accuracy
`δ₀ = δ * |S_k| / (√2 * C_{k,n} * ‖M_coeff⁻¹‖)` and rescaling by `C_{k,n} / |S_k|` estimates
`β_k(σ) / |S_k|` to additive accuracy `δ` with quantum measurement probability at least `64 / π⁴`
and total circuit cost at most
`((8 π + 8) √2 * ‖M_coeff⁻¹‖ * C_lgz) * ((n * k + κ * n) * (C_{k,n} / (δ * |S_k|)))`. -/
theorem thm_normalized_betti_estimation_general {X : Type*} [PseudoMetricSpace X] {n k : ℕ}
    (pts : Fin n → X) (d : ℝ)
    (hkn : k + 1 ≤ n) (s₀ : AllKSubsets n k)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE (vietorisRipsComplex pts d) k U_PE p₀)
    {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1)
    (hM_unit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (coeffMatrix (diagTwoMatrix a₀ a₁) (diagTwoMatrix b₀ b₁))))
    (hM_inv_ge : 1 ≤ ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (coeffMatrix (diagTwoMatrix a₀ a₁) (diagTwoMatrix b₀ b₁)))‖)
    {δ T_obs T_ρ C_lgz : ℝ}
    (hSk_pos : 0 < (kSimplices (vietorisRipsComplex pts d) k).card)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hTobs : 0 ≤ T_obs) (hTρ : 0 ≤ T_ρ)
    (hLGZ : T_obs + T_ρ ≤ C_lgz * ((n : ℝ) * (k : ℝ) +
      hodgeConditionNumber (vietorisRipsComplex pts d) k * (n : ℝ))) :
    let K := vietorisRipsComplex pts d
    let M₁ := diagTwoMatrix a₀ a₁
    let M₂ := diagTwoMatrix b₀ b₁
    let MinvNorm := ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix M₁ M₂))‖
    let Ckn : ℝ := (Nat.choose n (k + 1) : ℝ)
    let Sk : ℝ := ((kSimplices K k).card : ℝ)
    let δ₀ : ℝ := δ * Sk / (Real.sqrt 2 * Ckn * MinvNorm)
    let gridM : ℕ := rallGridSize δ₀
    have hδ₀_pos : 0 < δ₀ :=
      div_pos (mul_pos hδ (Nat.cast_pos.mpr hSk_pos))
        (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_pos.mpr (Nat.choose_pos hkn)))
          (lt_of_lt_of_le zero_lt_one hM_inv_ge))
    have : NeZero gridM := ⟨Nat.ne_of_gt (rallGridSize_pos hδ₀_pos)⟩
    (64 : ℝ) / Real.pi ^ 4 ≤
      Cslib.Quantum.measureProb
        (bettiJointQaeState K k U_PE p₀ s₀ a₀ a₁ b₀ b₁ gridM)
        (Finset.univ.filter fun p ↦
          ‖normalizedBettiLinearEstimator K k M₁ M₂ gridM p.1.1 p.2.1 -
            ((bettiNumber K k : ℂ) / ((kSimplices K k).card : ℂ))‖ ≤ δ) ∧
    2 * rallCircuitCost T_obs T_ρ gridM ≤
      ((8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm * C_lgz) *
        (((n : ℝ) * (k : ℝ) + hodgeConditionNumber K k * (n : ℝ)) *
          (Ckn / (δ * Sk))) := by
  intro K M₁ M₂ MinvNorm Ckn Sk δ₀ gridM hδ₀_pos hNeZ
  have hC_pos : 0 < Ckn := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hSk_rpos : 0 < Sk := Nat.cast_pos.mpr hSk_pos
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmi_pos : 0 < MinvNorm := lt_of_lt_of_le zero_lt_one hM_inv_ge
  have hSk_le_C : Sk ≤ Ckn := by
    change ((kSimplices K k).card : ℝ) ≤ (Nat.choose n (k + 1) : ℝ)
    exact_mod_cast card_kSimplices_le_choose K k
  have hsq_ge : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have hδ₀_le_one : δ₀ ≤ 1 := by
    rw [show δ₀ = δ * Sk / (Real.sqrt 2 * Ckn * MinvNorm) from rfl, div_le_one (by positivity)]
    have h1 : δ * Sk ≤ Ckn := by nlinarith
    have h2 : Ckn ≤ Real.sqrt 2 * Ckn := by nlinarith
    have h3 : Real.sqrt 2 * Ckn ≤ Real.sqrt 2 * Ckn * MinvNorm := by
      have : 0 ≤ Real.sqrt 2 * Ckn := by positivity
      nlinarith
    linarith
  have hUρ_unit := purificationUnitary_mem_unitaryGroup K k hPE.unitary s₀
  have hBE₁ := isBlockEncoding_bettiObs n k p₀ ha₀ ha₁
  have hBE₂ := isBlockEncoding_bettiObs n k p₀ hb₀ hb₁
  have hH₁ := bettiObservable_isHermitian n k p₀ a₀ a₁
  have hH₂ := bettiObservable_isHermitian n k p₀ b₀ b₁
  have ⟨hprob₁, hcost₁⟩ := lemma_rall_hermitian hBE₁ hH₁ hUρ_unit s₀ ((p₀, s₀), false)
    hδ₀_pos hδ₀_le_one hTobs hTρ
  have ⟨hprob₂, _⟩ := lemma_rall_hermitian hBE₂ hH₂ hUρ_unit s₀ ((p₀, s₀), false)
    hδ₀_pos hδ₀_le_one hTobs hTρ
  have hρ_eq : Cslib.Quantum.partialTraceLeft
      (Cslib.Quantum.pureState ((purificationUnitary K k U_PE s₀).toEuclideanLin
        (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))))) = rhoState K k U_PE p₀ :=
    partialTraceLeft_pureState_purificationUnitary K k U_PE p₀ s₀
  refine ⟨?_, ?_⟩
  · set S₁ := Finset.univ.filter fun p : ZMod gridM ×
        (Bool × (((Bool × Unit) × Bool) × (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)))) ↦
      ‖(rallEstimate gridM p.1 : ℂ) - (bettiObservable n k p₀ a₀ a₁ * rhoState K k U_PE p₀).trace‖ ≤
        δ₀
    set S₂ := Finset.univ.filter fun p : ZMod gridM ×
        (Bool × (((Bool × Unit) × Bool) × (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)))) ↦
      ‖(rallEstimate gridM p.1 : ℂ) - (bettiObservable n k p₀ b₀ b₁ * rhoState K k U_PE p₀).trace‖ ≤
        δ₀
    have hp1 : (8 : ℝ) / Real.pi ^ 2 ≤
        Cslib.Quantum.measureProb
          (rallQaeState (bettiObsBlockEncoding n k p₀ a₀ a₁) (purificationUnitary K k U_PE s₀)
            ((false, ()), false) s₀ ((p₀, s₀), false) gridM) S₁ := by
      simpa only [S₁, hρ_eq] using hprob₁
    have hp2 : (8 : ℝ) / Real.pi ^ 2 ≤
        Cslib.Quantum.measureProb
          (rallQaeState (bettiObsBlockEncoding n k p₀ b₀ b₁) (purificationUnitary K k U_PE s₀)
            ((false, ()), false) s₀ ((p₀, s₀), false) gridM) S₂ := by
      simpa only [S₂, hρ_eq] using hprob₂
    have hsub : S₁ ×ˢ S₂ ⊆ Finset.univ.filter fun p ↦
        ‖normalizedBettiLinearEstimator K k M₁ M₂ gridM p.1.1 p.2.1 -
          ((bettiNumber K k : ℂ) / ((kSimplices K k).card : ℂ))‖ ≤ δ := by
      intro ⟨p₁, p₂⟩ hp
      rw [Finset.mem_product] at hp
      have h1 : ‖(rallEstimate gridM p₁.1 : ℂ) -
          (bettiObservable n k p₀ a₀ a₁ * rhoState K k U_PE p₀).trace‖ ≤ δ₀ :=
        (Finset.mem_filter.mp hp.1).2
      have h2 : ‖(rallEstimate gridM p₂.1 : ℂ) -
          (bettiObservable n k p₀ b₀ b₁ * rhoState K k U_PE p₀).trace‖ ≤ δ₀ :=
        (Finset.mem_filter.mp hp.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      set Mc := Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix M₁ M₂)
      set Z₁ : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![(bettiNumber K k : ℂ) / (Nat.choose n (k + 1) : ℂ),
          nonSimplexZeroPhaseTrace K k U_PE p₀ / (Nat.choose n (k + 1) : ℂ)]
      set Y₁ : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![(bettiObservable n k p₀ a₀ a₁ * rhoState K k U_PE p₀).trace,
          (bettiObservable n k p₀ b₀ b₁ * rhoState K k U_PE p₀).trace]
      set Y₂ : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![(rallEstimate gridM p₁.1 : ℂ), (rallEstimate gridM p₂.1 : ℂ)]
      set Z₂ : EuclideanSpace ℂ (Fin 2) := Ring.inverse Mc Y₂
      have hMZ₁ : Mc Z₁ = Y₁ := normalized_betti_linear_system_eq K k hPE M₁ M₂
      have hMZ₂ : Mc Z₂ = Y₂ := by
        change (Mc * Ring.inverse Mc) Y₂ = Y₂
        rw [Ring.mul_inverse_cancel Mc hM_unit]
        rfl
      have hcoord := betti_coord_error_le hM_unit hMZ₁ hMZ₂ (le_of_lt hδ₀_pos) h1 h2
      have hC_cne : (Nat.choose n (k + 1) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hkn))
      have hSk_cne : ((kSimplices K k).card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSk_pos)
      have hdiff_eq : normalizedBettiLinearEstimator K k M₁ M₂ gridM p₁.1 p₂.1 -
          ((bettiNumber K k : ℂ) / ((kSimplices K k).card : ℂ)) =
          ((Nat.choose n (k + 1) : ℂ) / ((kSimplices K k).card : ℂ)) *
            (Z₂.ofLp 0 - Z₁.ofLp 0) := by
        unfold normalizedBettiLinearEstimator
        simp only [Z₂, Z₁, Mc, Y₂, Matrix.cons_val_zero]
        field_simp [hC_cne, hSk_cne]
      rw [hdiff_eq, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      have hscale_nn : 0 ≤ Ckn / Sk := by positivity
      calc (Ckn / Sk) * ‖Z₂.ofLp 0 - Z₁.ofLp 0‖
          ≤ (Ckn / Sk) * (Real.sqrt 2 * δ₀ * MinvNorm) := by gcongr
        _ = δ := by
            simp only [δ₀]
            field_simp [ne_of_gt hC_pos, ne_of_gt hSk_rpos, ne_of_gt hsq_pos, ne_of_gt hmi_pos]
    have h64 : (64 : ℝ) / Real.pi ^ 4 = ((8 : ℝ) / Real.pi ^ 2) * ((8 : ℝ) / Real.pi ^ 2) := by
      ring
    calc (64 : ℝ) / Real.pi ^ 4
        = ((8 : ℝ) / Real.pi ^ 2) * ((8 : ℝ) / Real.pi ^ 2) := h64
      _ ≤ Cslib.Quantum.measureProb
            (rallQaeState (bettiObsBlockEncoding n k p₀ a₀ a₁) (purificationUnitary K k U_PE s₀)
              ((false, ()), false) s₀ ((p₀, s₀), false) gridM) S₁ *
          Cslib.Quantum.measureProb
            (rallQaeState (bettiObsBlockEncoding n k p₀ b₀ b₁) (purificationUnitary K k U_PE s₀)
              ((false, ()), false) s₀ ((p₀, s₀), false) gridM) S₂ :=
            mul_le_mul hp1 hp2 (by positivity) (le_trans (by positivity) hp1)
      _ = Cslib.Quantum.measureProb (bettiJointQaeState K k U_PE p₀ s₀ a₀ a₁ b₀ b₁ gridM)
            (S₁ ×ˢ S₂) := (measureProb_prodState_product _ _ S₁ S₂).symm
      _ ≤ _ := Cslib.Quantum.measureProb_mono _ hsub
  · have hdiv_δ₀ : (T_obs + T_ρ) / δ₀ =
        Real.sqrt 2 * MinvNorm * (T_obs + T_ρ) * (Ckn / (δ * Sk)) := by
      simp only [δ₀]
      field_simp [ne_of_gt hδ, ne_of_gt hSk_rpos, ne_of_gt hC_pos, ne_of_gt hsq_pos,
        ne_of_gt hmi_pos]
    have hconst_nn : 0 ≤ (8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm := by positivity
    have hfrac_nn : 0 ≤ Ckn / (δ * Sk) := by positivity
    calc 2 * rallCircuitCost T_obs T_ρ gridM
        ≤ 2 * ((4 * Real.pi + 4) * ((T_obs + T_ρ) / δ₀)) := by gcongr
      _ = (8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm *
            ((T_obs + T_ρ) * (Ckn / (δ * Sk))) := by
          rw [hdiv_δ₀]; ring
      _ ≤ (8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm *
            ((C_lgz * ((n : ℝ) * (k : ℝ) + hodgeConditionNumber K k * (n : ℝ))) *
              (Ckn / (δ * Sk))) := by
          gcongr
      _ = ((8 * Real.pi + 8) * Real.sqrt 2 * MinvNorm * C_lgz) *
            (((n : ℝ) * (k : ℝ) + hodgeConditionNumber K k * (n : ℝ)) *
              (Ckn / (δ * Sk))) := by ring

/-- **Theorem 3** (`Estimating k-th Normalized Betti number`, `main.tex:289–292`, canonical
observables `M₁ = |1⟩⟨1|` and `M₂ = |0⟩⟨0|`):
Given the same conditions as Theorem 2 with `|S_k| > 0` and additive accuracy `0 < δ ≤ 1`, the
normalized `k`-th Betti number `β_k(σ) / |S_k|` is estimated within additive error `δ` with
quantum measurement probability at least `64 / π⁴` and total time complexity at most
`((8 π + 8) √2 * C_lgz) * ((n * k + κ * n) * (C_{k,n} / (δ * |S_k|)))`. -/
theorem thm_normalized_betti_estimation {X : Type*} [PseudoMetricSpace X] {n k : ℕ}
    (pts : Fin n → X) (d : ℝ)
    (hkn : k + 1 ≤ n) (s₀ : AllKSubsets n k)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE (vietorisRipsComplex pts d) k U_PE p₀)
    {δ T_obs T_ρ C_lgz : ℝ}
    (hSk_pos : 0 < (kSimplices (vietorisRipsComplex pts d) k).card)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hTobs : 0 ≤ T_obs) (hTρ : 0 ≤ T_ρ)
    (hLGZ : T_obs + T_ρ ≤ C_lgz * ((n : ℝ) * (k : ℝ) +
      hodgeConditionNumber (vietorisRipsComplex pts d) k * (n : ℝ))) :
    let K := vietorisRipsComplex pts d
    let Ckn : ℝ := (Nat.choose n (k + 1) : ℝ)
    let Sk : ℝ := ((kSimplices K k).card : ℝ)
    let δ₀ : ℝ := δ * Sk / (Real.sqrt 2 * Ckn)
    let gridM : ℕ := rallGridSize δ₀
    have hδ₀_pos : 0 < δ₀ :=
      div_pos (mul_pos hδ (Nat.cast_pos.mpr hSk_pos))
        (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_pos.mpr (Nat.choose_pos hkn)))
    have : NeZero gridM := ⟨Nat.ne_of_gt (rallGridSize_pos hδ₀_pos)⟩
    (64 : ℝ) / Real.pi ^ 4 ≤
      Cslib.Quantum.measureProb
        (bettiJointQaeState K k U_PE p₀ s₀ 0 1 1 0 gridM)
        (Finset.univ.filter fun p ↦
          ‖normalizedBettiLinearEstimator K k (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)
              gridM p.1.1 p.2.1 -
            ((bettiNumber K k : ℂ) / ((kSimplices K k).card : ℂ))‖ ≤ δ) ∧
    2 * rallCircuitCost T_obs T_ρ gridM ≤
      ((8 * Real.pi + 8) * Real.sqrt 2 * C_lgz) *
        (((n : ℝ) * (k : ℝ) + hodgeConditionNumber K k * (n : ℝ)) *
          (Ckn / (δ * Sk))) := by
  intro K Ckn Sk δ₀ gridM hδ₀_pos hNeZ
  have hM1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)) =
      1 := by
    rw [coeffMatrix_canonical_eq_one, map_one]
  have hM_unit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0))) := by
    rw [hM1]; exact isUnit_one
  have hMinv : ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)))‖ = 1 := by
    rw [hM1, Ring.inverse_one]
    exact norm_one
  have hgen := thm_normalized_betti_estimation_general pts d hkn s₀ hPE
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hM_unit (le_of_eq hMinv.symm) hSk_pos hδ hδ1 hTobs hTρ hLGZ
  have hgrid : rallGridSize (δ * Sk /
      (Real.sqrt 2 * Ckn *
        ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)))‖)) = gridM := by
    change rallGridSize (δ * Sk /
      (Real.sqrt 2 * Ckn *
        ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)))‖)) =
      rallGridSize (δ * Sk / (Real.sqrt 2 * Ckn))
    rw [hMinv, mul_one]
  have : NeZero (rallGridSize (δ * Sk /
      (Real.sqrt 2 * Ckn *
        ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)))‖))) :=
    hgrid.symm ▸ hNeZ
  have hprob : ∀ {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂], M₁ = M₂ →
      ((64 : ℝ) / Real.pi ^ 4 ≤
        Cslib.Quantum.measureProb
          (bettiJointQaeState K k U_PE p₀ s₀ 0 1 1 0 M₁)
          (Finset.univ.filter fun p ↦
            ‖normalizedBettiLinearEstimator K k (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)
                M₁ p.1.1 p.2.1 -
              ((bettiNumber K k : ℂ) / ((kSimplices K k).card : ℂ))‖ ≤ δ)) →
      ((64 : ℝ) / Real.pi ^ 4 ≤
        Cslib.Quantum.measureProb
          (bettiJointQaeState K k U_PE p₀ s₀ 0 1 1 0 M₂)
          (Finset.univ.filter fun p ↦
            ‖normalizedBettiLinearEstimator K k (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)
                M₂ p.1.1 p.2.1 -
              ((bettiNumber K k : ℂ) / ((kSimplices K k).card : ℂ))‖ ≤ δ)) := by
    rintro M₁ M₂ h₁ h₂ rfl
    exact fun h ↦ by convert h
  refine ⟨hprob hgrid hgen.1, ?_⟩
  simpa only [hgrid, hMinv, mul_one] using hgen.2

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses (`C_4` Unit Square in `ℝ²`) -/

/-- Unconditional joint-hypothesis non-vacuity witness for **Theorem 2** and **Theorem 3** on a
genuine non-degenerate geometric Vietoris–Rips complex: the 4 corners of the unit square `[0, 1]²`
in `ℝ²` at length scale `d = 1` (`C_4`, with `C_{1,4} = 6`, `|S_1| = 4`, `β_1 = 1 > 0`,
`β_1 / |S_1| = 1/4`, and constructive `idealPhaseEstimationUnitary`). -/
theorem unitSquare_nonvacuity_witness :
    let K := vietorisRipsComplex unitSquarePoints 1
    let δ₁ : ℝ := (1 / 10 : ℝ) * (bettiNumber K 1 : ℝ) /
      (Real.sqrt 2 * (Nat.choose 4 (1 + 1) : ℝ))
    let δ₂ : ℝ := (1 / 10 : ℝ) * ((kSimplices K 1).card : ℝ) /
      (Real.sqrt 2 * (Nat.choose 4 (1 + 1) : ℝ))
    let M₁ : ℕ := rallGridSize δ₁
    let M₂ : ℕ := rallGridSize δ₂
    have hδ₁ : 0 < δ₁ := by
      have hK : K = cliqueComplex cycleFourGraph := vietorisRipsComplex_unitSquare_eq_cycleFour
      have hb : bettiNumber K 1 = 1 := by rw [hK]; exact bettiNumber_cycleFour_one
      change 0 < (1 / 10 : ℝ) * (bettiNumber K 1 : ℝ) / (Real.sqrt 2 * (Nat.choose 4 (1 + 1) : ℝ))
      rw [hb]; norm_num [Nat.choose]
    have hδ₂ : 0 < δ₂ := by
      have hK : K = cliqueComplex cycleFourGraph := vietorisRipsComplex_unitSquare_eq_cycleFour
      have hc : (kSimplices K 1).card = 4 := by rw [hK]; exact card_kSimplices_cycleFour_one
      change 0 < (1 / 10 : ℝ) * ((kSimplices K 1).card : ℝ) /
        (Real.sqrt 2 * (Nat.choose 4 (1 + 1) : ℝ))
      rw [hc]; norm_num [Nat.choose]
    have : NeZero M₁ := ⟨Nat.ne_of_gt (rallGridSize_pos hδ₁)⟩
    have : NeZero M₂ := ⟨Nat.ne_of_gt (rallGridSize_pos hδ₂)⟩
    Nat.choose 4 (1 + 1) = 6 ∧
    (kSimplices K 1).card = 4 ∧
    bettiNumber K 1 = 1 ∧
    IsZeroEigenResolventPE K 1 (idealPhaseEstimationUnitary K 1) false ∧
    ∃ (s₀ : AllKSubsets 4 1),
      ((64 : ℝ) / Real.pi ^ 4 ≤
        Cslib.Quantum.measureProb
          (bettiJointQaeState K 1 (idealPhaseEstimationUnitary K 1) false s₀ 0 1 1 0 M₁)
          (Finset.univ.filter fun p ↦
            ‖bettiLinearEstimator 4 1 (diagTwoMatrix 0 1) (diagTwoMatrix 1 0) M₁ p.1.1 p.2.1 -
              (bettiNumber K 1 : ℂ)‖ ≤ (1 / 10 : ℝ) * (bettiNumber K 1 : ℝ))) ∧
      ((64 : ℝ) / Real.pi ^ 4 ≤
        Cslib.Quantum.measureProb
          (bettiJointQaeState K 1 (idealPhaseEstimationUnitary K 1) false s₀ 0 1 1 0 M₂)
          (Finset.univ.filter fun p ↦
            ‖normalizedBettiLinearEstimator K 1 (diagTwoMatrix 0 1) (diagTwoMatrix 1 0)
                M₂ p.1.1 p.2.1 -
              ((bettiNumber K 1 : ℂ) / ((kSimplices K 1).card : ℂ))‖ ≤ (1 / 10 : ℝ))) := by
  intro K δ₁ δ₂ M₁ M₂ hδ₁ hδ₂ hNeZ₁ hNeZ₂
  have hK : K = cliqueComplex cycleFourGraph := vietorisRipsComplex_unitSquare_eq_cycleFour
  have hcard : (kSimplices K 1).card = 4 := by rw [hK]; exact card_kSimplices_cycleFour_one
  have hbetti : bettiNumber K 1 = 1 := by rw [hK]; exact bettiNumber_cycleFour_one
  have hPE : IsZeroEigenResolventPE K 1 (idealPhaseEstimationUnitary K 1) false :=
    isZeroEigenResolventPE_ideal K 1
  have hs₀ : ({0, 1} : Finset (Fin 4)) ∈ allKSubsets 4 1 := by
    rw [mem_allKSubsets]; decide
  let s₀ : AllKSubsets 4 1 := ⟨{0, 1}, hs₀⟩
  have hthm2 := thm_betti_estimation unitSquarePoints 1 (by omega) s₀ hPE
    (by rw [hbetti]; omega) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
    le_rfl le_rfl (C_lgz := 1) (by
      have hκ := hodgeConditionNumber_pos K 1
      norm_num; linarith)
  have hthm3 := thm_normalized_betti_estimation unitSquarePoints 1
    (by omega) s₀ hPE (by rw [hcard]; omega)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
    le_rfl le_rfl (C_lgz := 1) (by
      have hκ := hodgeConditionNumber_pos K 1
      norm_num; linarith)
  refine ⟨by decide, hcard, hbetti, hPE, s₀, hthm2.1, hthm3.1⟩

end Papers.arxiv_2403_04686
