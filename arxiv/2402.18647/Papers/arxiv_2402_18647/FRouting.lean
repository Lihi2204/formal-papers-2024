module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.NLQC
import Papers.arxiv_2402_18647.FRoutingTeleportation
import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance

/-!
# Rank lower bounds on $f$-routing and $\Omega(1)$ entanglement bounds

Formalizes Section 3.1 (Lemma 3, Definition 4, Lemma 5, Lemma 6, and equations `eq:rankbound` and
`eq:rankboundnegation`) and Appendix A (`appendix:trivialbounds`) of `arXiv:2402.18647`.

## Main definitions

* `Papers.arxiv_2402_18647.fRoutingStructureFn`, `fRoutingStructureFnOne`: Definition 4
  (`def:structurefunction`), the real-valued structure function `g(x, y)`.
* `Papers.arxiv_2402_18647.MatchesZeroPattern`: zero-pattern predicate `g x y = 0 ↔ f (x, y) = 0`.
* `Papers.arxiv_2402_18647.minZeroPatternRank`: minimal real matrix rank `rank g|_f` over all
  real matrices matching the zero pattern of `f`.

## Main results

* `Papers.arxiv_2402_18647.midStateBob_eq_prod_iff`: Lemma 3 (`lemma:f=0tensorproduct`),
  characterizing `ρ_{RM'} = ρ_R ⊗ ρ_{M'} ↔ f(x, y) = 0` for both the sharp threshold
  `ε₁ < 1 - 1/|Q|` and Winter's entropic threshold (`midStateBob_ne_prod_of_bob_recovery_winter`).
* `Papers.arxiv_2402_18647.fRoutingStructureFn_eq_zero_iff`: Lemma 5
  (`g(x, y) = 0 ↔ f(x, y) = 0`).
* `Papers.arxiv_2402_18647.fRoutingStructureFn_eq_sum_prod`: Lemma 6 (`g(x, y) = ∑_{i=1}^{d_E^4}
  f_i(x) f'_i(y)` with real factors) and `rank_fRoutingStructureFn_le` (`rank g ≤ d_E^4`).
* `Papers.arxiv_2402_18647.fRoutingCostZero_ge_quarter_log_rank` (`eq:rankbound`) and
  `Papers.arxiv_2402_18647.fRoutingCostOne_ge_quarter_log_rank` (`eq:rankboundnegation`).
* `Papers.arxiv_2402_18647.fRouting_perfect_entropy_lower_bound` and
  `Papers.arxiv_2402_18647.fRouting_robust_entropy_lower_bound`: Appendix A
  (`appendix:trivialbounds`) `Ω(1)` entanglement lower bounds.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Lemma 3 (`lemma:f=0tensorproduct`): Tensor-product characterization of `f(x, y) = 0` -/

section Lemma3

variable {X Y Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- Forward direction of Lemma 3: if Alice can recover `Q` with fidelity `1` on `(x, y)`, then
Bob's mid-protocol state decouples as `ρ_{RM'} = ρ_R ⊗ ρ_{M'}`. -/
theorem midStateBob_eq_prod_of_perfect_alice (P : NLQCProtocol X Y Q) (x : X) (y : Y)
    (hrec : ∃ D : QuantumChannel P.M Q,
      1 ≤ rootFidelity ((D.idTensor Q).apply (P.midStateAlice x y))
        (pureState (maxEntangled Q))) :
    P.midStateBob x y =
      Cslib.Quantum.partialTraceRight (P.midStateBob x y) ⊗ₖ
        Cslib.Quantum.partialTraceLeft (P.midStateBob x y) := by
  obtain ⟨D, hD⟩ := hrec
  let σ := (D.idTensor Q).apply (P.midStateAlice x y)
  have hσ_dm : IsDensityMatrix σ :=
    (D.idTensor Q).isDensityMatrix_apply (P.isDensityMatrix_midStateAlice x y)
  have hψ_dm : IsDensityMatrix (pureState (maxEntangled Q)) :=
    isDensityMatrix_pureState norm_maxEntangled
  -- `rootFidelity σ Ψ⁺ ≥ 1` forces `σ = Ψ⁺` by upper Fuchs–van de Graaf!
  have htd := traceDistance_le_sqrt_one_sub_rootFidelity_sq hσ_dm hψ_dm
  have hsq : 1 - rootFidelity σ (pureState (maxEntangled Q)) ^ 2 ≤ 0 := by nlinarith
  rw [Real.sqrt_eq_zero_of_nonpos hsq] at htd
  have hσ_eq : σ = pureState (maxEntangled Q) := by
    have hnn := traceNorm_nonneg (σ - pureState (maxEntangled Q))
    unfold traceDistance at htd
    exact sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp (by linarith))
  -- Data processing: `2 log₂ |Q| = I(R:Q)_{Ψ⁺} = I(R:Q)_σ ≤ I(R:M)_{ρ_{RM}}`.
  have hdp := quantumMutualInfo_idTensor_le D (P.isDensityMatrix_midStateAlice x y)
  change quantumMutualInfo σ ≤ quantumMutualInfo (P.midStateAlice x y) at hdp
  rw [hσ_eq, quantumMutualInfo_maxEntangled] at hdp
  -- Monogamy: `I(R:M) + I(R:M') ≤ 2 S(R) = 2 log₂ |Q|`.
  have hmono := quantumMutualInfo_add_le_two_mul_entropy (P.isDensityMatrix_midState x y)
  dsimp only at hmono
  rw [← P.midStateAlice_eq_partialTraceRight_midState,
    ← P.midStateBob_eq_partialTraceRight_midState, P.partialTraceRight_midState,
    Cslib.Quantum.vonNeumannEntropy_maximallyMixed] at hmono
  have hMI_nn := quantumMutualInfo_nonneg (P.isDensityMatrix_midStateBob x y)
  have hMI_zero : quantumMutualInfo (P.midStateBob x y) = 0 := by linarith
  exact (quantumMutualInfo_eq_zero_iff (P.isDensityMatrix_midStateBob x y)).mp hMI_zero

/-- Sharp converse of Lemma 3: if Bob can recover `Q` with root fidelity `≥ 1 - ε₁` where
`ε₁ < 1 - 1/|Q|`, then `ρ_{RM'} ≠ ρ_R ⊗ ρ_{M'}`. -/
theorem midStateBob_ne_prod_of_bob_recovery (P : NLQCProtocol X Y Q) (x : X) (y : Y)
    {ε₁ : ℝ} (hε₁ : ε₁ < 1 - (Fintype.card Q : ℝ)⁻¹)
    (hrec : ∃ D : QuantumChannel P.M' Q,
      1 - ε₁ ≤ rootFidelity ((D.idTensor Q).apply (P.midStateBob x y))
        (pureState (maxEntangled Q))) :
    P.midStateBob x y ≠
      Cslib.Quantum.partialTraceRight (P.midStateBob x y) ⊗ₖ
        Cslib.Quantum.partialTraceLeft (P.midStateBob x y) := by
  intro hprod
  obtain ⟨D, hD⟩ := hrec
  rw [hprod, P.partialTraceRight_midStateBob, apply_idTensor_kronecker] at hD
  have hτ : IsDensityMatrix (D.apply (Cslib.Quantum.partialTraceLeft (P.midStateBob x y))) :=
    D.isDensityMatrix_apply (P.isDensityMatrix_midStateBob x y).partialTraceLeft
  rw [rootFidelity_maximallyMixed_kronecker_maxEntangled hτ] at hD
  linarith

/-- Winter-continuity converse of Lemma 3 (matching `main.tex` L581–603):
if `0 ≤ ε₁ ≤ 1`, `μ = √(2 ε₁ - ε₁^2)`, and
`2 μ log₂ |Q| + (1 + μ) h(μ / (1 + μ)) < 2 log₂ |Q|`, then `ρ_{RM'} ≠ ρ_R ⊗ ρ_{M'}`. -/
theorem midStateBob_ne_prod_of_bob_recovery_winter (P : NLQCProtocol X Y Q) (x : X) (y : Y)
    {ε₁ : ℝ} (hε₁_1 : ε₁ ≤ 1)
    (hthresh : let μ := Real.sqrt (2 * ε₁ - ε₁ ^ 2)
      2 * μ * Real.logb 2 (Fintype.card Q) + (1 + μ) * binaryEntropyBits (μ / (1 + μ)) <
        2 * Real.logb 2 (Fintype.card Q))
    (hrec : ∃ D : QuantumChannel P.M' Q,
      1 - ε₁ ≤ rootFidelity ((D.idTensor Q).apply (P.midStateBob x y))
        (pureState (maxEntangled Q))) :
    P.midStateBob x y ≠
      Cslib.Quantum.partialTraceRight (P.midStateBob x y) ⊗ₖ
        Cslib.Quantum.partialTraceLeft (P.midStateBob x y) := by
  intro hprod
  obtain ⟨D, hD⟩ := hrec
  let σ := (D.idTensor Q).apply (P.midStateBob x y)
  have hσ_dm : IsDensityMatrix σ :=
    (D.idTensor Q).isDensityMatrix_apply (P.isDensityMatrix_midStateBob x y)
  have hψ_dm : IsDensityMatrix (pureState (maxEntangled Q)) :=
    isDensityMatrix_pureState norm_maxEntangled
  set μ := Real.sqrt (2 * ε₁ - ε₁ ^ 2)
  have hμ_nn : 0 ≤ μ := Real.sqrt_nonneg _
  have htd_le : traceDistance (pureState (maxEntangled Q)) σ ≤ μ := by
    have h1 := traceDistance_le_sqrt_one_sub_rootFidelity_sq hσ_dm hψ_dm
    have hcomm : traceDistance (pureState (maxEntangled Q)) σ =
        traceDistance σ (pureState (maxEntangled Q)) := by
      unfold traceDistance; rw [traceNorm_sub_comm]
    rw [hcomm]
    refine le_trans h1 (Real.sqrt_le_sqrt ?_)
    have h1me : 0 ≤ 1 - ε₁ := by linarith
    have hsq : (1 - ε₁) ^ 2 ≤ rootFidelity σ (pureState (maxEntangled Q)) ^ 2 :=
      pow_le_pow_left₀ h1me hD 2
    nlinarith
  have hw := conditionalEntropy_continuity hψ_dm hσ_dm hμ_nn htd_le
  have hR_eq : Cslib.Quantum.partialTraceRight σ =
      Cslib.Quantum.partialTraceRight (pureState (maxEntangled Q)) := by
    dsimp only [σ]
    rw [QuantumChannel.partialTraceRight_apply_idTensor, P.partialTraceRight_midStateBob,
      Cslib.Quantum.partialTraceRight_pureState_maxEntangled]
  have hMI_diff : quantumMutualInfo (pureState (maxEntangled Q)) - quantumMutualInfo σ =
      conditionalEntropy σ - conditionalEntropy (pureState (maxEntangled Q)) := by
    rw [quantumMutualInfo_eq_sub_conditionalEntropy, quantumMutualInfo_eq_sub_conditionalEntropy,
      hR_eq]
    ring
  have hMI_pos : 0 < quantumMutualInfo σ := by
    have hbd := (abs_le.mp hw).1
    rw [quantumMutualInfo_maxEntangled] at hMI_diff
    linarith
  have hdp := quantumMutualInfo_idTensor_le D (P.isDensityMatrix_midStateBob x y)
  have h0 := (quantumMutualInfo_eq_zero_iff (P.isDensityMatrix_midStateBob x y)).mpr hprod
  change quantumMutualInfo σ ≤ quantumMutualInfo (P.midStateBob x y) at hdp
  linarith

/-- For `|Q| ≥ 2` and `ε₁ = 0.05` (in fact any `0 ≤ ε₁ ≤ 0.05`), Winter's entropic threshold
strictly holds (matching `main.tex` L603). -/
theorem winter_threshold_holds_of_le_one_twentieth {d : ℕ} (hd : 2 ≤ d)
    {ε₁ : ℝ} (h0 : 0 ≤ ε₁) (h1 : ε₁ ≤ 1 / 20) :
    let μ := Real.sqrt (2 * ε₁ - ε₁ ^ 2)
    2 * μ * Real.logb 2 (d : ℝ) + (1 + μ) * binaryEntropyBits (μ / (1 + μ)) <
      2 * Real.logb 2 (d : ℝ) := by
  dsimp only
  set μ := Real.sqrt (2 * ε₁ - ε₁ ^ 2)
  have hμ_nn : 0 ≤ μ := Real.sqrt_nonneg _
  have hμ_lt : μ < 1 / 3 := by
    have hsq : 2 * ε₁ - ε₁ ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith
    have hlt := Real.sqrt_lt_sqrt (by nlinarith) hsq
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)] using hlt
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hd)
  have h1μ : 0 < 1 + μ := by linarith
  have hp0 : 0 ≤ μ / (1 + μ) := div_nonneg hμ_nn h1μ.le
  have hp1 : μ / (1 + μ) ≤ 1 := (div_le_one h1μ).mpr (by linarith)
  have haux_le : (1 + μ) * binaryEntropyBits (μ / (1 + μ)) ≤ 1 + μ := by
    nlinarith [binaryEntropyBits_le_one hp0 hp1]
  nlinarith

/-- **Lemma 3 (`lemma:f=0tensorproduct`)**: for an `f`-routing protocol that is perfectly correct
on `0`-instances and `ε₁`-correct on `1`-instances with `ε₁ < 1 - 1/|Q|` (in particular `ε₁ = 0.05`
for qubits `|Q| = 2`), `ρ_{RM'}(x, y) = ρ_R ⊗ ρ_{M'}` iff `f (x, y) = false`. -/
theorem midStateBob_eq_prod_iff {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₁ : ℝ}
    (hε₁ : ε₁ < 1 - (Fintype.card Q : ℝ)⁻¹) (hP : IsFRoutingCorrect P f 0 ε₁) (x : X) (y : Y) :
    P.midStateBob x y =
      Cslib.Quantum.partialTraceRight (P.midStateBob x y) ⊗ₖ
        Cslib.Quantum.partialTraceLeft (P.midStateBob x y) ↔ f (x, y) = false := by
  constructor
  · intro hprod
    cases hf : f (x, y)
    · rfl
    · exfalso
      exact midStateBob_ne_prod_of_bob_recovery P x y hε₁ (hP.2 x y hf) hprod
  · intro hf
    have hrec := hP.1 x y hf
    simp only [sub_zero] at hrec
    exact midStateBob_eq_prod_of_perfect_alice P x y hrec

/-- Symmetric Lemma 3 (swapping `0` and `1` instances): if `P` is `(ε₀, 0)`-correct with
`ε₀ < 1 - 1/|Q|`, then `ρ_{RM}(x, y) = ρ_R ⊗ ρ_M` iff `f (x, y) = true`. -/
theorem midStateAlice_eq_prod_iff {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₀ : ℝ}
    (hε₀ : ε₀ < 1 - (Fintype.card Q : ℝ)⁻¹) (hP : IsFRoutingCorrect P f ε₀ 0) (x : X) (y : Y) :
    P.midStateAlice x y =
      Cslib.Quantum.partialTraceRight (P.midStateAlice x y) ⊗ₖ
        Cslib.Quantum.partialTraceLeft (P.midStateAlice x y) ↔ f (x, y) = true := by
  have hsw := midStateBob_eq_prod_iff hε₀ (isFRoutingCorrect_swapOutputs hP) x y
  have hEq : (P.swapOutputs.midStateBob x y =
        Cslib.Quantum.partialTraceRight (P.swapOutputs.midStateBob x y) ⊗ₖ
          Cslib.Quantum.partialTraceLeft (P.swapOutputs.midStateBob x y)) ↔
      (P.midStateAlice x y =
        Cslib.Quantum.partialTraceRight (P.midStateAlice x y) ⊗ₖ
          Cslib.Quantum.partialTraceLeft (P.midStateAlice x y)) := by
    constructor <;> intro h <;> ext ⟨r₁, m₁⟩ ⟨r₂, m₂⟩
    · have hm := congrFun (congrFun h (r₁, m₁)) (r₂, m₂)
      simp only [kroneckerMap_apply] at hm ⊢
      rw [← P.midStateBob_swapOutputs]; exact hm
    · have hm := congrFun (congrFun h (r₁, m₁)) (r₂, m₂)
      simp only [kroneckerMap_apply] at hm ⊢
      rw [P.midStateBob_swapOutputs]; exact hm
  rw [← hEq, hsw]
  cases f (x, y) <;> simp

end Lemma3

/-! ### Definition 4, Lemma 5, Lemma 6, and rank lower bounds (`eq:rankbound`) -/

section RankBounds

variable {X Y Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Definition 4 (`def:structurefunction`)**: the real-valued structure function
`g(x, y) = Tr((ρ_{RM'} - (I / |Q|) ⊗ ρ_{M'})²)` of an `f`-routing protocol. -/
noncomputable def fRoutingStructureFn (P : NLQCProtocol X Y Q) (x : X) (y : Y) : ℝ :=
  let Δ := P.midStateBob x y -
    ((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)) ⊗ₖ
      Cslib.Quantum.partialTraceLeft (P.midStateBob x y)
  (Δ * Δ).trace.re

/-- Dual structure function `g₁(x, y) = Tr((ρ_{RM} - (I / |Q|) ⊗ ρ_M)²)` for `FR_1(f)`. -/
noncomputable def fRoutingStructureFnOne (P : NLQCProtocol X Y Q) (x : X) (y : Y) : ℝ :=
  fRoutingStructureFn P.swapOutputs x y

theorem fRoutingStructureFn_nonneg [Nonempty Q] (P : NLQCProtocol X Y Q) (x : X) (y : Y) :
    0 ≤ fRoutingStructureFn P x y := by
  unfold fRoutingStructureFn
  have hρ := (P.isDensityMatrix_midStateBob x y).posSemidef.isHermitian
  have hM' := (P.isDensityMatrix_midStateBob x y).partialTraceLeft.posSemidef.isHermitian
  have hmix : ((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
  have hkr : (((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)) ⊗ₖ
      Cslib.Quantum.partialTraceLeft (P.midStateBob x y)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_kronecker, hmix.eq, hM'.eq]
  exact trace_mul_self_re_nonneg (hρ.sub hkr)

/-- **Lemma 5**: in a `(0, ε₁)`-correct `f`-routing protocol (`ε₁ < 1 - 1/|Q|`),
`g(x, y) = 0 ↔ f (x, y) = false`. -/
theorem fRoutingStructureFn_eq_zero_iff [Nonempty Q] {P : NLQCProtocol X Y Q}
    {f : X × Y → Bool} {ε₁ : ℝ} (hε₁ : ε₁ < 1 - (Fintype.card Q : ℝ)⁻¹)
    (hP : IsFRoutingCorrect P f 0 ε₁) (x : X) (y : Y) :
    fRoutingStructureFn P x y = 0 ↔ f (x, y) = false := by
  unfold fRoutingStructureFn
  have hρ := (P.isDensityMatrix_midStateBob x y).posSemidef.isHermitian
  have hM' := (P.isDensityMatrix_midStateBob x y).partialTraceLeft.posSemidef.isHermitian
  have hmix : ((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
  have hkr : (((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)) ⊗ₖ
      Cslib.Quantum.partialTraceLeft (P.midStateBob x y)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_kronecker, hmix.eq, hM'.eq]
  rw [trace_mul_self_re_eq_zero_iff (hρ.sub hkr), sub_eq_zero, ← P.partialTraceRight_midStateBob]
  exact midStateBob_eq_prod_iff hε₁ hP x y

/-- Dual Lemma 5: in an `(ε₀, 0)`-correct `f`-routing protocol (`ε₀ < 1 - 1/|Q|`),
`g₁(x, y) = 0 ↔ f (x, y) = true`. -/
theorem fRoutingStructureFnOne_eq_zero_iff [Nonempty Q] {P : NLQCProtocol X Y Q}
    {f : X × Y → Bool} {ε₀ : ℝ} (hε₀ : ε₀ < 1 - (Fintype.card Q : ℝ)⁻¹)
    (hP : IsFRoutingCorrect P f ε₀ 0) (x : X) (y : Y) :
    fRoutingStructureFnOne P x y = 0 ↔ f (x, y) = true := by
  unfold fRoutingStructureFnOne
  have h := fRoutingStructureFn_eq_zero_iff hε₀ (isFRoutingCorrect_swapOutputs hP) x y
  cases hf : f (x, y) <;> simpa [hf] using h

/-- Simplification `main.tex` L653:
`Tr((ρ_{RM'} - (I / |Q|) ⊗ ρ_{M'})²) = Tr(ρ_{RM'}²) - (1 / |Q|) Tr(ρ_{M'}²)`. -/
private theorem fRoutingStructureFn_eq_trace_sub [Nonempty Q] (P : NLQCProtocol X Y Q)
    (x : X) (y : Y) :
    fRoutingStructureFn P x y =
      ((P.midStateBob x y * P.midStateBob x y).trace -
        (Fintype.card Q : ℂ)⁻¹ *
          (Cslib.Quantum.partialTraceLeft (P.midStateBob x y) *
            Cslib.Quantum.partialTraceLeft (P.midStateBob x y)).trace).re := by
  let ρ := P.midStateBob x y
  let ρM := Cslib.Quantum.partialTraceLeft ρ
  let I_Q : Matrix Q Q ℂ := (Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)
  have hQ_ne : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Q)).ne'
  have hcross1 : (ρ * (I_Q ⊗ₖ ρM)).trace = (Fintype.card Q : ℂ)⁻¹ * (ρM * ρM).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply, I_Q,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ r : Q, ∀ m : P.M',
        ∑ p : Q × P.M',
          ρ (r, m) p * ((Fintype.card Q : ℂ)⁻¹ * (if p.1 = r then 1 else 0) * ρM p.2 m) =
        (Fintype.card Q : ℂ)⁻¹ * ∑ m' : P.M', ρ (r, m) (r, m') * ρM m' m := fun r m => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp only [↓reduceIte, mul_one, Finset.mul_sum]
        refine sum_congr rfl fun m' _ => by ring
      · intro r' _ hr'; simp [hr']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    trans ∑ r : Q, ∑ m : P.M',
        (Fintype.card Q : ℂ)⁻¹ * ∑ m' : P.M', ρ (r, m) (r, m') * ρM m' m
    · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => h1 r m
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun m' _ => ?_
    rw [← Finset.sum_mul, ← Cslib.Quantum.partialTraceLeft_apply]
  have hcross2 : ((I_Q ⊗ₖ ρM) * ρ).trace = (Fintype.card Q : ℂ)⁻¹ * (ρM * ρM).trace := by
    rw [Matrix.trace_mul_comm, hcross1]
  have hsq : ((I_Q ⊗ₖ ρM) * (I_Q ⊗ₖ ρM)).trace = (Fintype.card Q : ℂ)⁻¹ * (ρM * ρM).trace := by
    rw [← mul_kronecker_mul, Matrix.trace_kronecker]
    have hIQ : (I_Q * I_Q).trace = (Fintype.card Q : ℂ)⁻¹ := by
      simp only [I_Q, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_one, smul_eq_mul]
      field_simp [hQ_ne]
    rw [hIQ]
  unfold fRoutingStructureFn
  change ((ρ - I_Q ⊗ₖ ρM) * (ρ - I_Q ⊗ₖ ρM)).trace.re = _
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, hcross1, hcross2, hsq]
  congr 1
  ring

/-- **Lemma 6**: an `f`-routing protocol whose resource state has Schmidt rank `d_E` has a
structure function `g(x, y) = ∑_{i : Fin (d_E^4)} f_i(x) * f'_i(y)` with real-valued factors. -/
theorem fRoutingStructureFn_eq_sum_prod [Nonempty Q] (P : NLQCProtocol X Y Q) :
    ∃ (fA : Fin (P.resourceSchmidtRank ^ 4) → X → ℝ)
      (fB : Fin (P.resourceSchmidtRank ^ 4) → Y → ℝ),
      ∀ x y, fRoutingStructureFn P x y = ∑ i, fA i x * fB i y := by
  rw [P.resourceSchmidtRank_eq]
  set d := schmidtRank P.resource
  obtain ⟨s, HL, HR, hHL, hHR, hdecomp⟩ := exists_hermitian_tensor_decomp P.resource
  let eR : (Q × P.M₀') × P.M₁' ≃ Q × P.M' := Equiv.prodAssoc Q P.M₀' P.M₁'
  let A (x : X) (α : Fin (d ^ 2)) : Matrix (Q × P.M₀') (Q × P.M₀') ℂ :=
    ((P.aliceToBob x).idTensor Q).apply
      (reindex (Equiv.prodAssoc Q Q P.L) (Equiv.prodAssoc Q Q P.L)
        (pureState (maxEntangled Q) ⊗ₖ HL α))
  let B (y : Y) (α : Fin (d ^ 2)) : Matrix P.M₁' P.M₁' ℂ :=
    (P.bobToBob y).apply (HR α)
  have hA_herm : ∀ x α, (A x α).IsHermitian := fun x α => by
    refine ((P.aliceToBob x).idTensor Q).isHermitian_apply ?_
    have hkr : (pureState (maxEntangled Q) ⊗ₖ HL α).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_kronecker,
        (posSemidef_pureState _).isHermitian.eq, (hHL α).eq]
    rw [Matrix.IsHermitian, reindex_apply, conjTranspose_submatrix, hkr.eq]
  have hB_herm : ∀ y α, (B y α).IsHermitian := fun y α =>
    (P.bobToBob y).isHermitian_apply (hHR α)
  have hAL_herm : ∀ x α, (Cslib.Quantum.partialTraceLeft (A x α)).IsHermitian := fun x α => by
    ext m₁ m₂
    simp only [conjTranspose_apply, Cslib.Quantum.partialTraceLeft_apply, star_sum]
    refine sum_congr rfl fun q _ => ?_
    simpa only [conjTranspose_apply] using congrFun (congrFun (hA_herm x α).eq (q, m₁)) (q, m₂)
  let e4 : Fin (d ^ 4) ≃ Fin (d ^ 2) × Fin (d ^ 2) :=
    (finCongr (by ring : d ^ 4 = d ^ 2 * d ^ 2)).trans finProdFinEquiv.symm
  let fA : Fin (d ^ 4) → X → ℝ := fun i x =>
    let p := e4 i
    s p.1 * s p.2 *
      ((A x p.1 * A x p.2).trace.re -
        (Fintype.card Q : ℝ)⁻¹ *
          (Cslib.Quantum.partialTraceLeft (A x p.1) *
            Cslib.Quantum.partialTraceLeft (A x p.2)).trace.re)
  let fB : Fin (d ^ 4) → Y → ℝ := fun i y =>
    let p := e4 i
    (B y p.1 * B y p.2).trace.re
  refine ⟨fA, fB, fun x y => ?_⟩
  have hρ := midStateBob_of_hermitian_decomp P x y s HL HR hdecomp
  dsimp only at hρ
  have hρM : Cslib.Quantum.partialTraceLeft (P.midStateBob x y) =
      ∑ α : Fin (d ^ 2), (s α : ℂ) • (Cslib.Quantum.partialTraceLeft (A x α) ⊗ₖ B y α) := by
    rw [hρ]
    ext ⟨m₀', m₁'⟩ ⟨n₀', n₁'⟩
    simp only [Cslib.Quantum.partialTraceLeft_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, reindex_apply, submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  have htr1 : (P.midStateBob x y * P.midStateBob x y).trace =
      ∑ α : Fin (d ^ 2), ∑ β : Fin (d ^ 2),
        ((s α * s β : ℝ) : ℂ) * ((A x α * A x β).trace * (B y α * B y β).trace) := by
    rw [hρ, Matrix.sum_mul, Matrix.trace_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]
    have hmul_re : (reindex eR eR (A x α ⊗ₖ B y α) * reindex eR eR (A x β ⊗ₖ B y β)).trace =
        (A x α * A x β).trace * (B y α * B y β).trace := by
      have h1 : reindex eR eR (A x α ⊗ₖ B y α) * reindex eR eR (A x β ⊗ₖ B y β) =
          reindex eR eR ((A x α ⊗ₖ B y α) * (A x β ⊗ₖ B y β)) := by
        rw [reindex_apply, reindex_apply, reindex_apply]
        exact Matrix.submatrix_mul_equiv (A x α ⊗ₖ B y α) (A x β ⊗ₖ B y β) eR.symm eR.symm eR.symm
      rw [h1, ← mul_kronecker_mul]
      have htr_re : (reindex eR eR ((A x α * A x β) ⊗ₖ (B y α * B y β))).trace =
          ((A x α * A x β) ⊗ₖ (B y α * B y β)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, reindex_apply, submatrix_apply]
        exact eR.symm.sum_comp (fun i => ((A x α * A x β) ⊗ₖ (B y α * B y β)) i i)
      rw [htr_re, Matrix.trace_kronecker]
    rw [hmul_re, Complex.ofReal_mul]
    ring
  have htr2 : (Cslib.Quantum.partialTraceLeft (P.midStateBob x y) *
        Cslib.Quantum.partialTraceLeft (P.midStateBob x y)).trace =
      ∑ α : Fin (d ^ 2), ∑ β : Fin (d ^ 2),
        ((s α * s β : ℝ) : ℂ) *
          ((Cslib.Quantum.partialTraceLeft (A x α) *
            Cslib.Quantum.partialTraceLeft (A x β)).trace * (B y α * B y β).trace) := by
    rw [hρM, Matrix.sum_mul, Matrix.trace_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, ← mul_kronecker_mul, Matrix.trace_kronecker, Complex.ofReal_mul]
    ring
  rw [fRoutingStructureFn_eq_trace_sub, htr1, htr2, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Complex.re_sum]
  have hrhs : ∑ i : Fin (d ^ 4), fA i x * fB i y =
      ∑ α : Fin (d ^ 2), ∑ β : Fin (d ^ 2),
        (s α * s β * ((A x α * A x β).trace.re - (Fintype.card Q : ℝ)⁻¹ *
          (Cslib.Quantum.partialTraceLeft (A x α) *
            Cslib.Quantum.partialTraceLeft (A x β)).trace.re)) * (B y α * B y β).trace.re :=
    (e4.sum_comp (fun p =>
      (s p.1 * s p.2 * ((A x p.1 * A x p.2).trace.re - (Fintype.card Q : ℝ)⁻¹ *
        (Cslib.Quantum.partialTraceLeft (A x p.1) *
          Cslib.Quantum.partialTraceLeft (A x p.2)).trace.re)) *
        (B y p.1 * B y p.2).trace.re)).trans (Fintype.sum_prod_type _)
  rw [hrhs]
  refine sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.re_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [trace_mul_eq_ofReal_re_of_isHermitian (hA_herm x α) (hA_herm x β),
    trace_mul_eq_ofReal_re_of_isHermitian (hB_herm y α) (hB_herm y β),
    trace_mul_eq_ofReal_re_of_isHermitian (hAL_herm x α) (hAL_herm x β)]
  have hcoe : (Fintype.card Q : ℂ)⁻¹ = (((Fintype.card Q : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hcoe]
  norm_cast
  ring

/-- Matrix rank of the real structure matrix `g(x, y)` is at most `d_E ^ 4`. -/
theorem rank_fRoutingStructureFn_le [Fintype Y] [Nonempty Q] (P : NLQCProtocol X Y Q) :
    (Matrix.of (fRoutingStructureFn P)).rank ≤ P.resourceSchmidtRank ^ 4 := by
  obtain ⟨fA, fB, hfact⟩ := fRoutingStructureFn_eq_sum_prod P
  let A : Matrix X (Fin (P.resourceSchmidtRank ^ 4)) ℝ := Matrix.of fun x i => fA i x
  let B : Matrix (Fin (P.resourceSchmidtRank ^ 4)) Y ℝ := Matrix.of fun i y => fB i y
  have hmul : Matrix.of (fRoutingStructureFn P) = A * B := by
    ext x y
    simpa only [Matrix.mul_apply, A, B, of_apply] using hfact x y
  rw [hmul]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

/-- Matrix rank of the dual structure matrix `g₁(x, y)` is at most `d_E ^ 4`. -/
theorem rank_fRoutingStructureFnOne_le [Fintype Y] [Nonempty Q] (P : NLQCProtocol X Y Q) :
    (Matrix.of (fRoutingStructureFnOne P)).rank ≤ P.resourceSchmidtRank ^ 4 := by
  rw [← P.resourceSchmidtRank_swapOutputs]
  exact rank_fRoutingStructureFn_le P.swapOutputs

/-- A real matrix `g : Matrix X Y ℝ` matches the zero pattern of `f : X × Y → Bool` when
`g x y = 0 ↔ f (x, y) = false`. -/
@[expose] def MatchesZeroPattern {X Y : Type*} (g : Matrix X Y ℝ) (f : X × Y → Bool) : Prop :=
  ∀ x y, g x y = 0 ↔ f (x, y) = false

/-- Minimal real matrix rank `rank g|_f` over all real matrices `g` matching the zero pattern
of `f` (`g x y = 0 ↔ f (x, y) = false`). -/
noncomputable def minZeroPatternRank {X Y : Type*} [Fintype Y] (f : X × Y → Bool) : ℕ :=
  sInf { r : ℕ | ∃ g : Matrix X Y ℝ, MatchesZeroPattern g f ∧ g.rank = r }

theorem minZeroPatternRank_le_of_matches {X Y : Type*} [Fintype Y] {f : X × Y → Bool}
    {g : Matrix X Y ℝ} (hg : MatchesZeroPattern g f) :
    minZeroPatternRank f ≤ g.rank :=
  Nat.sInf_le ⟨g, hg, rfl⟩

theorem le_minZeroPatternRank_iff {X Y : Type*} [Fintype Y] {f : X × Y → Bool} {k : ℕ} :
    k ≤ minZeroPatternRank f ↔ ∀ g : Matrix X Y ℝ, MatchesZeroPattern g f → k ≤ g.rank := by
  have hne : { r : ℕ | ∃ g : Matrix X Y ℝ, MatchesZeroPattern g f ∧ g.rank = r }.Nonempty := by
    let g₀ : Matrix X Y ℝ := Matrix.of fun x y => if f (x, y) then 1 else 0
    refine ⟨g₀.rank, g₀, fun x y => ?_, rfl⟩
    cases hf : f (x, y) <;> simp [g₀, hf]
  constructor
  · intro hk g hg
    exact le_trans hk (minZeroPatternRank_le_of_matches hg)
  · intro hall
    refine le_csInf hne ?_
    rintro r ⟨g, hg, rfl⟩
    exact hall g hg

/-- Per-protocol rank lower bound (`eq:rankbound` for any `(0, ε₁)`-correct protocol with
`ε₁ < 1 - 1/|Q|`): `log₂ d_E ≥ (1/4) log₂ (minZeroPatternRank f)`. -/
theorem entanglementCost_ge_quarter_log_rank_zero [Fintype Y] [Nonempty Q]
    {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₁ : ℝ}
    (hε₁ : ε₁ < 1 - (Fintype.card Q : ℝ)⁻¹) (hP : IsFRoutingCorrect P f 0 ε₁)
    (hrpos : 0 < minZeroPatternRank f) :
    (1 / 4 : ℝ) * Real.logb 2 (minZeroPatternRank f : ℝ) ≤ P.entanglementCost := by
  have hmatch : MatchesZeroPattern (Matrix.of (fRoutingStructureFn P)) f :=
    fRoutingStructureFn_eq_zero_iff hε₁ hP
  have hrank : minZeroPatternRank f ≤ P.resourceSchmidtRank ^ 4 :=
    le_trans (minZeroPatternRank_le_of_matches hmatch) (rank_fRoutingStructureFn_le P)
  have hr_pos : (0 : ℝ) < minZeroPatternRank f := Nat.cast_pos.mpr hrpos
  have hlog : Real.logb 2 (minZeroPatternRank f : ℝ) ≤
      Real.logb 2 ((P.resourceSchmidtRank : ℝ) ^ 4) := by
    refine Real.logb_le_logb_of_le one_lt_two hr_pos ?_
    exact_mod_cast hrank
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  rw [P.entanglementCost_eq]
  linarith

/-- Per-protocol dual rank lower bound (`eq:rankboundnegation` for any `(ε₀, 0)`-correct protocol
with `ε₀ < 1 - 1/|Q|`): `log₂ d_E ≥ (1/4) log₂ (minZeroPatternRank (¬f))`. -/
theorem entanglementCost_ge_quarter_log_rank_one [Fintype Y] [Nonempty Q]
    {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₀ : ℝ}
    (hε₀ : ε₀ < 1 - (Fintype.card Q : ℝ)⁻¹) (hP : IsFRoutingCorrect P f ε₀ 0)
    (hrpos : 0 < minZeroPatternRank (fun p => !(f p))) :
    (1 / 4 : ℝ) * Real.logb 2 (minZeroPatternRank (fun p => !(f p)) : ℝ) ≤ P.entanglementCost := by
  have hEq : P.swapOutputs.entanglementCost = P.entanglementCost := by
    rw [NLQCProtocol.entanglementCost_eq, NLQCProtocol.entanglementCost_eq,
      P.resourceSchmidtRank_swapOutputs]
  rw [← hEq]
  exact entanglementCost_ge_quarter_log_rank_zero hε₀ (isFRoutingCorrect_swapOutputs hP) hrpos

/-- **Equation `eq:rankbound`**: `FR_0(f) ≥ (1/4) log₂ (rank g|_f)`. -/
theorem fRoutingCostZero_ge_quarter_log_rank {X Y : Type} [Finite X] [Fintype Y]
    (f : X × Y → Bool) (hrpos : 0 < minZeroPatternRank f) :
    (1 / 4 : ℝ) * Real.logb 2 (minZeroPatternRank f : ℝ) ≤ fRoutingCostZero f := by
  obtain ⟨P₀, hP₀⟩ := exists_fRoutingCorrect_zero_zero f
  have hP₀' : IsFRoutingCorrect P₀ f 0 (1 / 20) :=
    ⟨hP₀.1, fun x y hxy => let ⟨D, hD⟩ := hP₀.2 x y hxy; ⟨D, by linarith⟩⟩
  refine le_csInf ⟨P₀.entanglementCost, P₀, hP₀', rfl⟩ ?_
  rintro c ⟨P, hP, rfl⟩
  have hε₁ : (1 / 20 : ℝ) < 1 - (Fintype.card Bool : ℝ)⁻¹ := by norm_num
  exact entanglementCost_ge_quarter_log_rank_zero hε₁ hP hrpos

/-- **Equation `eq:rankboundnegation`**: `FR_1(f) ≥ (1/4) log₂ (rank g|_{¬f})`. -/
theorem fRoutingCostOne_ge_quarter_log_rank {X Y : Type} [Finite X] [Fintype Y]
    (f : X × Y → Bool) (hrpos : 0 < minZeroPatternRank (fun p => !(f p))) :
    (1 / 4 : ℝ) * Real.logb 2 (minZeroPatternRank (fun p => !(f p)) : ℝ) ≤ fRoutingCostOne f := by
  obtain ⟨P₀, hP₀⟩ := exists_fRoutingCorrect_zero_zero f
  have hP₀' : IsFRoutingCorrect P₀ f (1 / 20) 0 :=
    ⟨fun x y hxy => let ⟨D, hD⟩ := hP₀.1 x y hxy; ⟨D, by linarith⟩, hP₀.2⟩
  refine le_csInf ⟨P₀.entanglementCost, P₀, hP₀', rfl⟩ ?_
  rintro c ⟨P, hP, rfl⟩
  have hε₀ : (1 / 20 : ℝ) < 1 - (Fintype.card Bool : ℝ)⁻¹ := by norm_num
  exact entanglementCost_ge_quarter_log_rank_one hε₀ hP hrpos

end RankBounds

/-! ### Appendix A (`appendix:trivialbounds`): $\Omega(1)$ entanglement lower bounds -/

section AppendixA

private lemma reindex_sum {ι m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (s : Finset ι) (f : ι → Matrix m n ℂ) :
    reindex e₁ e₂ (∑ i ∈ s, f i) = ∑ i ∈ s, reindex e₁ e₂ (f i) := by
  ext i j; simp [reindex_apply, submatrix_apply, Matrix.sum_apply]

private lemma reindex_smul {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (c : ℂ) (M : Matrix m n ℂ) :
    reindex e₁ e₂ (c • M) = c • reindex e₁ e₂ M := by
  ext i j; simp [reindex_apply, submatrix_apply]

private lemma partialTraceLeft_sum {ι A B : Type*} [Fintype A] (s : Finset ι)
    (f : ι → Matrix (A × B) (A × B) ℂ) :
    Cslib.Quantum.partialTraceLeft (∑ i ∈ s, f i) =
    ∑ i ∈ s, Cslib.Quantum.partialTraceLeft (f i) := by
  ext b₁ b₂
  simp only [Cslib.Quantum.partialTraceLeft_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma partialTraceLeft_smul {A B : Type*} [Fintype A]
    (c : ℂ) (M : Matrix (A × B) (A × B) ℂ) :
    Cslib.Quantum.partialTraceLeft (c • M) = c • Cslib.Quantum.partialTraceLeft M := by
  ext b₁ b₂
  simp [Cslib.Quantum.partialTraceLeft_apply, Finset.mul_sum]

private lemma reindex_kronecker_hermitian_decomp {Q L R_E : Type*} {d : ℕ}
    (M : Matrix Q Q ℂ) (s : Fin d → ℝ) (HL : Fin d → Matrix L L ℂ)
    (HR : Fin d → Matrix R_E R_E ℂ) :
    reindex (Equiv.prodAssoc Q L R_E).symm (Equiv.prodAssoc Q L R_E).symm
      (M ⊗ₖ ∑ α, (s α : ℂ) • (HL α ⊗ₖ HR α)) =
    ∑ α, (s α : ℂ) • ((M ⊗ₖ HL α) ⊗ₖ HR α) := by
  ext ⟨⟨q₁, l₁⟩, r₁⟩ ⟨⟨q₂, l₂⟩, r₂⟩
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun α _ => by ring

variable {X Y Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]

private lemma matrix_prod_decomp {A B : Type*} [Fintype A] [DecidableEq A]
    (Z : Matrix (A × B) (A × B) ℂ) :
    Z = ∑ r₁ : A, ∑ r₂ : A,
      single r₁ r₂ (1 : ℂ) ⊗ₖ Matrix.of fun p q => Z (r₁, p) (r₂, q) := by
  ext ⟨r₁, p⟩ ⟨r₂, q⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
  rw [Finset.sum_eq_single r₁]
  · rw [Finset.sum_eq_single r₂]
    · simp
    · intro y' _ hy'; simp [hy']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x' _ hx'; simp [hx']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

omit [Nonempty Q] in
private lemma idTensor_apply_eq_of_apply_eq {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    {Φ₁ Φ₂ : QuantumChannel A B} (hEq : ∀ M, Φ₁.apply M = Φ₂.apply M)
    (Z : Matrix (Q × A) (Q × A) ℂ) :
    (Φ₁.idTensor Q).apply Z = (Φ₂.idTensor Q).apply Z := by
  rw [matrix_prod_decomp Z, map_sum, map_sum]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [map_sum, map_sum]
  exact sum_congr rfl fun r₂ _ => by
    rw [apply_idTensor_kronecker, apply_idTensor_kronecker, hEq]

omit [Nonempty Q] in
private lemma partialTraceRight_prodAssoc_eq_idTensor {C D : Type*}
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (Z : Matrix (Q × (C × D)) (Q × (C × D)) ℂ) :
    Cslib.Quantum.partialTraceRight
      (reindex (Equiv.prodAssoc Q C D).symm (Equiv.prodAssoc Q C D).symm Z) =
    ((partialTraceRightChan C D).idTensor Q).apply Z := by
  conv_rhs => rw [matrix_prod_decomp Z, map_sum]
  ext ⟨q₁, c₁⟩ ⟨q₂, c₂⟩
  rw [Matrix.sum_apply]
  simp_rw [map_sum, Matrix.sum_apply, apply_idTensor_kronecker, apply_partialTraceRightChan]
  rw [Finset.sum_eq_single q₁]
  · rw [Finset.sum_eq_single q₂]
    · simp [Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply]
    · intro y' _ hy'; simp [hy']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x' _ hx'; simp [hx']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

omit [Nonempty Q] in
private lemma partialTraceRight_comm_eq_idTensor_left {C D : Type*}
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (Z : Matrix (Q × (C × D)) (Q × (C × D)) ℂ) :
    Cslib.Quantum.partialTraceRight
      (reindex (Equiv.prodAssoc Q D C).symm (Equiv.prodAssoc Q D C).symm
        (reindex (Equiv.prodCongr (Equiv.refl Q) (Equiv.prodComm C D))
          (Equiv.prodCongr (Equiv.refl Q) (Equiv.prodComm C D)) Z)) =
    ((partialTraceLeftChan C D).idTensor Q).apply Z := by
  conv_rhs => rw [matrix_prod_decomp Z, map_sum]
  ext ⟨q₁, d₁⟩ ⟨q₂, d₂⟩
  rw [Matrix.sum_apply]
  simp_rw [map_sum, Matrix.sum_apply, apply_idTensor_kronecker, apply_partialTraceLeftChan]
  rw [Finset.sum_eq_single q₁]
  · rw [Finset.sum_eq_single q₂]
    · simp [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
        reindex_apply, submatrix_apply]
    · intro y' _ hy'; simp [hy']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x' _ hx'; simp [hx']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

omit [Nonempty Q] in
private lemma partialTraceLeft_apply_idTensor {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : QuantumChannel A B) (Z : Matrix (Q × A) (Q × A) ℂ) :
    Cslib.Quantum.partialTraceLeft ((Φ.idTensor Q).apply Z) =
    Φ.apply (Cslib.Quantum.partialTraceLeft Z) := by
  have hL : Cslib.Quantum.partialTraceLeft Z =
      ∑ r : Q, Matrix.of fun a₁ a₂ => Z (r, a₁) (r, a₂) := by
    ext a₁ a₂
    simp [Cslib.Quantum.partialTraceLeft_apply]
  rw [hL, map_sum]
  conv_lhs => rw [matrix_prod_decomp Z, map_sum]
  ext b₁ b₂
  simp only [Cslib.Quantum.partialTraceLeft_apply, Matrix.sum_apply]
  simp_rw [map_sum, Matrix.sum_apply, apply_idTensor_kronecker, kroneckerMap_apply, single_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_eq_single r₁]
  · rw [Finset.sum_eq_single r₁]
    · simp
    · intro r₂ _ hr₂; simp [hr₂]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro q _ hq; simp [Ne.symm hq]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma winter_mi_lower_bound {C : Type*} [Fintype C] [DecidableEq C]
    (ρ : Matrix (Q × C) (Q × C) ℂ) (hρ : IsDensityMatrix ρ)
    (hR : Cslib.Quantum.partialTraceRight ρ = (Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ))
    (D : QuantumChannel C Q) {ε : ℝ} (_ : 0 ≤ ε) (h1 : ε ≤ 1)
    (hfid : 1 - ε ≤ rootFidelity ((D.idTensor Q).apply ρ) (pureState (maxEntangled Q))) :
    let μ := Real.sqrt (2 * ε - ε ^ 2)
    2 * Real.logb 2 (Fintype.card Q) -
        (2 * μ * Real.logb 2 (Fintype.card Q) + (1 + μ) * binaryEntropyBits (μ / (1 + μ))) ≤
      quantumMutualInfo ρ := by
  dsimp only
  let σ := (D.idTensor Q).apply ρ
  have hσ_dm : IsDensityMatrix σ := (D.idTensor Q).isDensityMatrix_apply hρ
  have hψ_dm : IsDensityMatrix (pureState (maxEntangled Q)) :=
    isDensityMatrix_pureState norm_maxEntangled
  set μ := Real.sqrt (2 * ε - ε ^ 2)
  have htd : traceDistance (pureState (maxEntangled Q)) σ ≤ μ := by
    have hcomm : traceDistance (pureState (maxEntangled Q)) σ =
        traceDistance σ (pureState (maxEntangled Q)) := by
      unfold traceDistance; rw [traceNorm_sub_comm]
    rw [hcomm]
    refine le_trans (traceDistance_le_sqrt_one_sub_rootFidelity_sq hσ_dm hψ_dm)
      (Real.sqrt_le_sqrt ?_)
    have hsq : (1 - ε) ^ 2 ≤ rootFidelity σ (pureState (maxEntangled Q)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hfid 2
    nlinarith
  have hw := conditionalEntropy_continuity hψ_dm hσ_dm (Real.sqrt_nonneg _) htd
  have hR_eq : Cslib.Quantum.partialTraceRight σ =
      Cslib.Quantum.partialTraceRight (pureState (maxEntangled Q)) := by
    dsimp only [σ]
    rw [QuantumChannel.partialTraceRight_apply_idTensor, hR,
      Cslib.Quantum.partialTraceRight_pureState_maxEntangled]
  have hdiff : quantumMutualInfo (pureState (maxEntangled Q)) - quantumMutualInfo σ =
      conditionalEntropy σ - conditionalEntropy (pureState (maxEntangled Q)) := by
    rw [quantumMutualInfo_eq_sub_conditionalEntropy, quantumMutualInfo_eq_sub_conditionalEntropy,
      hR_eq]
    ring
  rw [quantumMutualInfo_maxEntangled] at hdiff
  have hdp := quantumMutualInfo_idTensor_le D hρ
  have hbd := (abs_le.mp hw).1
  change quantumMutualInfo σ ≤ quantumMutualInfo ρ at hdp
  linarith

/-- **Appendix A (general robust bound)**: if `f` has a row `x₀` with `f (x₀, y₀) = false` and
`f (x₀, y₁) = true`, and `P` is `(ε₀, ε₁)`-correct (`0 ≤ ε₀, ε₁ ≤ 1`), then the entanglement
entropy `S(R_E)` of the shared resource satisfies
`2 log₂ |Q| - (2 μ₀ log₂ |Q| + (1 + μ₀) h(μ₀/(1+μ₀))) - (2 μ₁ log₂ |Q| + (1 + μ₁) h(μ₁/(1+μ₁)))
  ≤ 2 S(R_E)` where `μ_i = √(2 ε_i - ε_i^2)`. -/
theorem fRouting_robust_entropy_lower_bound {P : NLQCProtocol X Y Q} {f : X × Y → Bool}
    {ε₀ ε₁ : ℝ} (hε₀_0 : 0 ≤ ε₀) (hε₀_1 : ε₀ ≤ 1) (hε₁_0 : 0 ≤ ε₁) (hε₁_1 : ε₁ ≤ 1)
    (hP : IsFRoutingCorrect P f ε₀ ε₁)
    (x₀ : X) (y₀ y₁ : Y) (hf0 : f (x₀, y₀) = false) (hf1 : f (x₀, y₁) = true) :
    let μ₀ := Real.sqrt (2 * ε₀ - ε₀ ^ 2)
    let μ₁ := Real.sqrt (2 * ε₁ - ε₁ ^ 2)
    2 * Real.logb 2 (Fintype.card Q) -
        (2 * μ₀ * Real.logb 2 (Fintype.card Q) +
          (1 + μ₀) * binaryEntropyBits (μ₀ / (1 + μ₀))) -
        (2 * μ₁ * Real.logb 2 (Fintype.card Q) +
          (1 + μ₁) * binaryEntropyBits (μ₁ / (1 + μ₁))) ≤
      2 * Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (pureState P.resource)) := by
  dsimp only
  set μ₀ := Real.sqrt (2 * ε₀ - ε₀ ^ 2)
  set μ₁ := Real.sqrt (2 * ε₁ - ε₁ ^ 2)
  let E_A := Fin (P.alice x₀).numKraus
  let VA : Matrix ((P.M₀ × P.M₀') × E_A) (Q × P.L) ℂ := (P.alice x₀).stinespringIsometry
  have hVA : VAᴴ * VA = 1 := (P.alice x₀).stinespringIsometry_conjTranspose_mul
  let A := P.M₀ × E_A
  let B := P.M₀'
  let eOut : ((P.M₀ × P.M₀') × E_A) ≃ (A × B) :=
    { toFun := fun ⟨⟨m₀, m₀'⟩, e⟩ => ⟨⟨m₀, e⟩, m₀'⟩
      invFun := fun ⟨⟨m₀, e⟩, m₀'⟩ => ⟨⟨m₀, m₀'⟩, e⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let UA_chan : QuantumChannel (Q × P.L) (A × B) := (ofEquiv eOut).comp (ofIsometry VA hVA)
  let e4 : ((A × B) × P.R_E) ≃ (A × (B × P.R_E)) := Equiv.prodAssoc A B P.R_E
  let prepChan : QuantumChannel Q (A × (B × P.R_E)) :=
    (ofEquiv e4).comp ((UA_chan.tensor (QuantumChannel.id P.R_E)).comp P.appendResourceChan)
  let ρ4 : Matrix (Q × (A × (B × P.R_E))) (Q × (A × (B × P.R_E))) ℂ :=
    (prepChan.idTensor Q).apply (pureState (maxEntangled Q))
  have hρ4_dm : IsDensityMatrix ρ4 :=
    (prepChan.idTensor Q).isDensityMatrix_apply (isDensityMatrix_pureState norm_maxEntangled)
  let ρRA : Matrix (Q × A) (Q × A) ℂ :=
    Cslib.Quantum.partialTraceRight
      (reindex (Equiv.prodAssoc Q A (B × P.R_E)).symm
        (Equiv.prodAssoc Q A (B × P.R_E)).symm ρ4)
  let ρRBR : Matrix (Q × (B × P.R_E)) (Q × (B × P.R_E)) ℂ :=
    Cslib.Quantum.partialTraceRight
      (reindex (Equiv.prodAssoc Q (B × P.R_E) A).symm (Equiv.prodAssoc Q (B × P.R_E) A).symm
        (reindex (Equiv.prodCongr (Equiv.refl Q) (Equiv.prodComm A (B × P.R_E)))
          (Equiv.prodCongr (Equiv.refl Q) (Equiv.prodComm A (B × P.R_E))) ρ4))
  let eSwapBR : (A × (B × P.R_E)) ≃ (B × (A × P.R_E)) :=
    { toFun := fun ⟨a, ⟨b, r⟩⟩ => ⟨b, ⟨a, r⟩⟩
      invFun := fun ⟨b, ⟨a, r⟩⟩ => ⟨a, ⟨b, r⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  let ρRAR : Matrix (Q × (A × P.R_E)) (Q × (A × P.R_E)) ℂ :=
    ((partialTraceLeftChan B (A × P.R_E)).comp (ofEquiv eSwapBR)
      |>.comp prepChan |>.idTensor Q).apply
      (pureState (maxEntangled Q))
  have hρRAR_dm : IsDensityMatrix ρRAR :=
    QuantumChannel.isDensityMatrix_apply _ (isDensityMatrix_pureState norm_maxEntangled)
  have hρRBR_chan : ρRBR =
      ((partialTraceLeftChan A (B × P.R_E)).comp prepChan |>.idTensor Q).apply
        (pureState (maxEntangled Q)) := by
    rw [apply_idTensor_comp]
    exact partialTraceRight_comm_eq_idTensor_left ρ4
  have hρRBR_dm : IsDensityMatrix ρRBR := by
    rw [hρRBR_chan]
    exact QuantumChannel.isDensityMatrix_apply _ (isDensityMatrix_pureState norm_maxEntangled)
  -- Step 1: Monogamy on `ρ4`: `I(R : A) + I(R : B R_E) ≤ 2 S(R) = 2 log₂ |Q|`.
  have hmono := quantumMutualInfo_add_le_two_mul_entropy hρ4_dm
  dsimp only at hmono
  have hR4 : Cslib.Quantum.partialTraceRight ρ4 =
      (Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ) := by
    dsimp only [ρ4]
    rw [QuantumChannel.partialTraceRight_apply_idTensor,
      Cslib.Quantum.partialTraceRight_pureState_maxEntangled]
  rw [hR4, Cslib.Quantum.vonNeumannEntropy_maximallyMixed] at hmono
  -- Step 2: Appendix A inequality on `ρRAR`: `I(R : A R_E) ≤ I(R : A) + 2 S(R_E)`.
  have happ := quantumMutualInfo_prod_le_add_two_mul_entropy hρRAR_dm
  dsimp only at happ
  have hQA_eq : Cslib.Quantum.partialTraceRight
      (reindex (Equiv.prodAssoc Q A P.R_E).symm (Equiv.prodAssoc Q A P.R_E).symm ρRAR) = ρRA := by
    dsimp only [ρRA]
    rw [partialTraceRight_prodAssoc_eq_idTensor ρRAR, partialTraceRight_prodAssoc_eq_idTensor ρ4]
    dsimp only [ρRAR, ρ4]
    rw [← apply_idTensor_comp, ← apply_idTensor_comp]
    refine idTensor_apply_eq_of_apply_eq (fun M => ?_) _
    simp only [apply_comp, apply_partialTraceRightChan, apply_partialTraceLeftChan, apply_ofEquiv]
    ext a₁ a₂
    simp only [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceLeft_apply,
      reindex_apply, submatrix_apply, eSwapBR, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hRE_eq : Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceLeft ρRAR) =
      Cslib.Quantum.partialTraceLeft (pureState P.resource) := by
    have hA_trace : ∀ (M : Matrix Q Q ℂ),
        Cslib.Quantum.partialTraceLeft
          (((partialTraceLeftChan B (A × P.R_E)).comp (ofEquiv eSwapBR) |>.comp prepChan).apply M) =
        M.trace • Cslib.Quantum.partialTraceLeft (pureState P.resource) := by
      intro M
      obtain ⟨s, HL, HR, _, _, hdecomp⟩ := exists_hermitian_tensor_decomp P.resource
      simp only [apply_comp, apply_partialTraceLeftChan, apply_ofEquiv, prepChan,
        NLQCProtocol.apply_appendResourceChan, hdecomp]
      rw [reindex_kronecker_hermitian_decomp, map_sum, reindex_sum, reindex_sum,
        partialTraceLeft_sum, partialTraceLeft_sum, partialTraceLeft_sum]
      ext r₁ r₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine sum_congr rfl fun α _ => ?_
      rw [map_smul, reindex_smul, reindex_smul, partialTraceLeft_smul, partialTraceLeft_smul,
        partialTraceLeft_smul, apply_tensor_kronecker, apply_id]
      simp only [Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.partialTraceLeft_apply,
        reindex_apply, submatrix_apply, kroneckerMap_apply, e4, eSwapBR, Equiv.coe_fn_symm_mk,
        Equiv.prodAssoc_symm_apply]
      have htr_UA : ∑ a : A, ∑ b : B, (UA_chan.apply (M ⊗ₖ HL α)) (a, b) (a, b) =
          M.trace * (HL α).trace := by
        have h1 : (UA_chan.apply (M ⊗ₖ HL α)).trace = (M ⊗ₖ HL α).trace :=
          UA_chan.trace_apply _
        rw [Matrix.trace_kronecker] at h1
        simpa only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using h1
      have hL_sum : ∑ a : A, ∑ b : B, (UA_chan.apply (M ⊗ₖ HL α)) (a, b) (a, b) * HR α r₁ r₂ =
          M.trace * ((HL α).trace * HR α r₁ r₂) := by
        simp_rw [← Finset.sum_mul, htr_UA]; ring
      rw [hL_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun l _ => sum_congr rfl fun q _ => by ring
    dsimp only [ρRAR]
    rw [partialTraceLeft_apply_idTensor, hA_trace,
      (isDensityMatrix_pureState norm_maxEntangled).partialTraceLeft.trace_eq_one, one_smul]
  rw [hQA_eq, hRE_eq] at happ
  -- Step 3: Local channels map `ρRAR ↦ midStateAlice x₀ y₀` and `ρRBR ↦ midStateBob x₀ y₁`.
  let postA : QuantumChannel (A × P.R_E) P.M :=
    (partialTraceRightChan P.M₀ E_A).tensor (P.bobToAlice y₀)
  have hpostA_eq : (postA.idTensor Q).apply ρRAR = P.midStateAlice x₀ y₀ := by
    have hbase : ∀ M : Matrix Q Q ℂ,
        (postA.comp ((partialTraceLeftChan B (A × P.R_E)).comp (ofEquiv eSwapBR) |>.comp
          prepChan)).apply M = (P.firstRoundChannelAlice x₀ y₀).apply M := by
      intro M
      obtain ⟨s, HL, HR, _, _, hdecomp⟩ := exists_hermitian_tensor_decomp P.resource
      rw [apply_firstRoundChannelAlice_of_decomp P x₀ y₀ (fun α => (s α : ℂ)) HL HR hdecomp]
      simp only [apply_comp, apply_partialTraceLeftChan, apply_ofEquiv, prepChan,
        NLQCProtocol.apply_appendResourceChan, hdecomp]
      rw [reindex_kronecker_hermitian_decomp, map_sum, reindex_sum, reindex_sum,
        partialTraceLeft_sum, map_sum]
      refine sum_congr rfl fun α _ => ?_
      rw [map_smul, reindex_smul, reindex_smul, partialTraceLeft_smul, map_smul,
        apply_tensor_kronecker, apply_id]
      have hptrB : Cslib.Quantum.partialTraceLeft
          (reindex eSwapBR eSwapBR (reindex e4 e4 (UA_chan.apply (M ⊗ₖ HL α) ⊗ₖ HR α))) =
          Cslib.Quantum.partialTraceRight (UA_chan.apply (M ⊗ₖ HL α)) ⊗ₖ HR α := by
        ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
        simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
          reindex_apply, submatrix_apply, kroneckerMap_apply, e4, eSwapBR, Equiv.coe_fn_symm_mk,
          Equiv.prodAssoc_symm_apply, Finset.sum_mul]
      rw [hptrB, apply_tensor_kronecker]
      congr 2
      rw [apply_partialTraceRightChan, NLQCProtocol.apply_aliceToAlice]
      dsimp only [UA_chan]
      rw [apply_comp, apply_ofEquiv, apply_ofIsometry, ← partialTraceRight_stinespring (P.alice x₀)]
      ext m₁ m₂
      simp only [Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
        eOut, Equiv.coe_fn_symm_mk]
      dsimp only [A, B, VA]
      exact Finset.sum_comm
    rw [NLQCProtocol.midStateAlice_eq]
    dsimp only [ρRAR]
    rw [← apply_idTensor_comp]
    exact idTensor_apply_eq_of_apply_eq hbase _
  let postB : QuantumChannel (B × P.R_E) P.M' :=
    (QuantumChannel.id P.M₀').tensor (P.bobToBob y₁)
  have hpostB_eq : (postB.idTensor Q).apply ρRBR = P.midStateBob x₀ y₁ := by
    have hbase : ∀ M : Matrix Q Q ℂ,
        (postB.comp ((partialTraceLeftChan A (B × P.R_E)).comp prepChan)).apply M =
        (P.firstRoundChannelBob x₀ y₁).apply M := by
      intro M
      obtain ⟨s, HL, HR, _, _, hdecomp⟩ := exists_hermitian_tensor_decomp P.resource
      rw [apply_firstRoundChannelBob_of_decomp P x₀ y₁ (fun α => (s α : ℂ)) HL HR hdecomp]
      simp only [apply_comp, apply_partialTraceLeftChan, apply_ofEquiv, prepChan,
        NLQCProtocol.apply_appendResourceChan, hdecomp]
      rw [reindex_kronecker_hermitian_decomp, map_sum, reindex_sum, partialTraceLeft_sum, map_sum]
      refine sum_congr rfl fun α _ => ?_
      rw [map_smul, reindex_smul, partialTraceLeft_smul, map_smul, apply_tensor_kronecker, apply_id]
      have hptrA : Cslib.Quantum.partialTraceLeft
          (reindex e4 e4 (UA_chan.apply (M ⊗ₖ HL α) ⊗ₖ HR α)) =
          Cslib.Quantum.partialTraceLeft (UA_chan.apply (M ⊗ₖ HL α)) ⊗ₖ HR α := by
        ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
        simp only [Cslib.Quantum.partialTraceLeft_apply, reindex_apply, submatrix_apply,
          kroneckerMap_apply, e4, Equiv.prodAssoc_symm_apply, Finset.sum_mul]
      rw [hptrA, apply_tensor_kronecker, apply_id]
      congr 2
      rw [NLQCProtocol.apply_aliceToBob]
      dsimp only [UA_chan]
      rw [apply_comp, apply_ofEquiv, apply_ofIsometry, ← partialTraceRight_stinespring (P.alice x₀)]
      ext m₁' m₂'
      simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
        reindex_apply, submatrix_apply, eOut, Equiv.coe_fn_symm_mk]
      dsimp only [A, B, VA]
      exact Fintype.sum_prod_type _
    rw [hρRBR_chan, NLQCProtocol.midStateBob_eq, ← apply_idTensor_comp]
    exact idTensor_apply_eq_of_apply_eq hbase _
  -- Step 4: Lower-bound `I(R : A R_E)` and `I(R : B R_E)` via DPI + Winter's Theorem 1!
  obtain ⟨D₀, hD₀⟩ := hP.1 x₀ y₀ hf0
  obtain ⟨D₁, hD₁⟩ := hP.2 x₀ y₁ hf1
  have hI0 : 2 * Real.logb 2 (Fintype.card Q) -
      (2 * μ₀ * Real.logb 2 (Fintype.card Q) +
        (1 + μ₀) * binaryEntropyBits (μ₀ / (1 + μ₀))) ≤
      quantumMutualInfo ρRAR := by
    have h1 := winter_mi_lower_bound (P.midStateAlice x₀ y₀) (P.isDensityMatrix_midStateAlice x₀ y₀)
      (P.partialTraceRight_midStateAlice x₀ y₀) D₀ hε₀_0 hε₀_1 hD₀
    have h2 := quantumMutualInfo_idTensor_le postA hρRAR_dm
    rw [hpostA_eq] at h2
    linarith
  have hI1 : 2 * Real.logb 2 (Fintype.card Q) -
      (2 * μ₁ * Real.logb 2 (Fintype.card Q) +
        (1 + μ₁) * binaryEntropyBits (μ₁ / (1 + μ₁))) ≤
      quantumMutualInfo ρRBR := by
    have h1 := winter_mi_lower_bound (P.midStateBob x₀ y₁) (P.isDensityMatrix_midStateBob x₀ y₁)
      (P.partialTraceRight_midStateBob x₀ y₁) D₁ hε₁_0 hε₁_1 hD₁
    have h2 := quantumMutualInfo_idTensor_le postB hρRBR_dm
    rw [hpostB_eq] at h2
    linarith
  linarith

/-- **Appendix A (perfect case)**: if `f` has a non-constant row `f (x₀, ·)` and `P` is a
perfectly correct `(0, 0)` `f`-routing protocol, then `S(R_E) ≥ log₂ |Q|` and
`P.entanglementCost ≥ log₂ |Q|`. -/
theorem fRouting_perfect_entropy_lower_bound {P : NLQCProtocol X Y Q} {f : X × Y → Bool}
    (hP : IsFRoutingCorrect P f 0 0)
    (x₀ : X) (y₀ y₁ : Y) (hf0 : f (x₀, y₀) = false) (hf1 : f (x₀, y₁) = true) :
    Real.logb 2 (Fintype.card Q) ≤
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (pureState P.resource)) ∧
    Real.logb 2 (Fintype.card Q) ≤ P.entanglementCost := by
  have h := fRouting_robust_entropy_lower_bound (le_refl 0) zero_le_one (le_refl 0) zero_le_one
    hP x₀ y₀ y₁ hf0 hf1
  simp only [mul_zero, zero_pow two_ne_zero, sub_self, Real.sqrt_zero, add_zero, zero_div,
    binaryEntropyBits_zero] at h
  have hS : Real.logb 2 (Fintype.card Q) ≤
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (pureState P.resource)) := by
    linarith
  refine ⟨hS, le_trans hS ?_⟩
  rw [P.entanglementCost_eq, P.resourceSchmidtRank_eq]
  exact vonNeumannEntropy_partialTraceLeft_pureState_le_logb_schmidtRank P.resource_norm

/-- **Appendix A (one-sided robust `Ω(1)` bound)**: any `(0, 0.05)`-correct or `(0.05, 0)`-correct
qubit `f`-routing protocol for a function `f` with a non-constant row `f (x₀, ·)` requires
Schmidt rank `d_E ≥ 2` (hence entanglement cost `≥ 1`). -/
theorem fRouting_one_sided_schmidtRank_ge_two {P : NLQCProtocol X Y Bool} {f : X × Y → Bool}
    (hP : IsFRoutingCorrect P f 0 (1 / 20) ∨ IsFRoutingCorrect P f (1 / 20) 0)
    (x₀ : X) (y₀ y₁ : Y) (hf0 : f (x₀, y₀) = false) (hf1 : f (x₀, y₁) = true) :
    2 ≤ P.resourceSchmidtRank := by
  have hS_pos : 0 < Cslib.Quantum.vonNeumannEntropy
      (Cslib.Quantum.partialTraceLeft (pureState P.resource)) := by
    rcases hP with h0 | h1
    · have h := fRouting_robust_entropy_lower_bound (le_refl 0) zero_le_one (by norm_num)
        (by norm_num) h0 x₀ y₀ y₁ hf0 hf1
      have hth := winter_threshold_holds_of_le_one_twentieth (d := 2) (le_refl 2) (by norm_num)
        (le_refl (1 / 20))
      simp only [Fintype.card_bool, Nat.cast_ofNat, mul_zero, zero_pow two_ne_zero, sub_self,
        Real.sqrt_zero, add_zero, zero_div, binaryEntropyBits_zero,
        Real.logb_self_eq_one one_lt_two, mul_one] at h hth
      linarith
    · have h := fRouting_robust_entropy_lower_bound (by norm_num) (by norm_num) (le_refl 0)
        zero_le_one h1 x₀ y₀ y₁ hf0 hf1
      have hth := winter_threshold_holds_of_le_one_twentieth (d := 2) (le_refl 2) (by norm_num)
        (le_refl (1 / 20))
      simp only [Fintype.card_bool, Nat.cast_ofNat, mul_zero, zero_pow two_ne_zero, sub_self,
        Real.sqrt_zero, add_zero, zero_div, binaryEntropyBits_zero,
        Real.logb_self_eq_one one_lt_two, mul_one] at h hth
      linarith
  have hlog_pos : 0 < P.entanglementCost := by
    rw [P.entanglementCost_eq, P.resourceSchmidtRank_eq]
    exact lt_of_lt_of_le hS_pos
      (vonNeumannEntropy_partialTraceLeft_pureState_le_logb_schmidtRank P.resource_norm)
  by_contra hlt
  push Not at hlt
  have hle1 : P.resourceSchmidtRank ≤ 1 := by omega
  have hpos := P.resourceSchmidtRank_pos
  have heq1 : P.resourceSchmidtRank = 1 := by omega
  rw [P.entanglementCost_eq, heq1] at hlog_pos
  simp at hlog_pos

end AppendixA

end Papers.arxiv_2402_18647
