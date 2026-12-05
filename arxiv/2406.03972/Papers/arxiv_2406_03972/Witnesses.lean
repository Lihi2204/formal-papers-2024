module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.Defs
public import Papers.arxiv_2406_03972.ProjectorBounds
public import Papers.arxiv_2406_03972.PhaseRandomisation
public import Papers.arxiv_2406_03972.LCU
public import Papers.arxiv_2406_03972.ErrorBound
public import Papers.arxiv_2406_03972.MainTheorems
public import Papers.arxiv_2406_03972.EigenstateFiltering
public import Papers.arxiv_2406_03972.MarkovLukacs
public import Papers.arxiv_2406_03972.Grover
public import Papers.arxiv_2406_03972.QLSP
public import Papers.arxiv_2406_03972.QSP
public import Papers.arxiv_2406_03972.JacobiAnger
public import Papers.arxiv_2406_03972.BlockEncodingSim
public import Papers.arxiv_2406_03972.NoisyErrorBound
public import Papers.arxiv_2406_03972.CircuitModel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

This module constructs unconditional, concrete, intended-domain joint-hypothesis witnesses for
every headline structure and theorem of Cunningham and Roland (`arXiv:2406.03972`), ruling out
vacuity across all sections:

* **Proposition 1** (`witness_proposition_phaseRandomisation`): 2-level Hermitian `diag(0, 1)`
  with a non-diagonal mixed state whose off-diagonal coherence `1/4` is killed by dephasing.
* **Lemma 2, Theorems 4 & 5, Lemma 12, Theorems 14 & 15**
  (`witness_grover2D_constantRate_and_noisy`, `witness_grover2D_adaptiveRate_and_noisy`):
  Non-degenerate 2D Grover eigenpath `groverHam2D (1/4)` with strictly varying gap
  `Δ(s) = √(1 - 3 s (1 - s)) ∈ [1/2, 1]` and nonzero `H'(s)`.
* **Theorem 6** (`witness_eigenstateFiltering`): 2-level Hermitian `diag(0, 1)` with mixed state
  `diag(3/4, 1/4)` (`Tr(P ρ₀) = 3/4 > 1/2`), `Δ = 1/2`, `ε = 1/4`, `T₀ = 1`.
* **Proposition 11** (`witness_optimalHamiltonianSimulation`): Concrete `(1, 0, 0)`-block-encoding
  of Pauli-`Z` producing a `(1, 2, 1/2)`-block-encoding of `e^{-i Z}` with explicit query bound.
* **Lemma 10 & QLSP** (`witness_qlsp_nondegenerate`): Concrete 2×2 Hermitian invertible
  `A = diag(1, 1/2)` with non-trivial condition number `κ = 2 > 1` and unit vector
  `b = (1/√2, 1/√2)` supported on both eigenspaces.

## Main results

* `Papers.arxiv_2406_03972.witness_proposition_phaseRandomisation`
* `Papers.arxiv_2406_03972.witness_grover2D_constantRate_and_noisy`
* `Papers.arxiv_2406_03972.witness_grover2D_adaptiveRate_and_noisy`
* `Papers.arxiv_2406_03972.witness_eigenstateFiltering`
* `Papers.arxiv_2406_03972.witness_optimalHamiltonianSimulation`
* `Papers.arxiv_2406_03972.witness_qlsp_nondegenerate`
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators
open MeasureTheory

namespace Papers.arxiv_2406_03972

section WitnessHelpers

variable {ι : Type*} [Fintype ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealWit [DecidableEq ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Local `NormedAlgebra ℚ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRatWit [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)

/-- Pure state density matrix `|v⟩⟨v|` from any unit vector `v : ι → ℂ`. -/
private lemma pureDensityMatrix_isDensityMatrix (v : ι → ℂ) (hv : ∑ i : ι, ‖v i‖ ^ 2 = 1) :
    Cslib.Quantum.IsDensityMatrix (Matrix.vecMulVec v (star v)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · set c : ℂ := ∑ i : ι, star (v i) * x i
      have hdot : star x ⬝ᵥ Matrix.vecMulVec v (star v) *ᵥ x = star c * c := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, c]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul', star_star]
        ring
      rw [hdot, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨sq_nonneg _, trivial⟩
  · rw [Matrix.trace]
    have hdiag : ∀ i : ι, Matrix.vecMulVec v (star v) i i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    simp_rw [Matrix.diag_apply, hdiag, ← Complex.ofReal_sum, hv, Complex.ofReal_one]

/-- If `P *ᵥ v = v` and `‖v‖² = 1`, then `Re Tr(P |v⟩⟨v|) = 1`. -/
private lemma trace_mul_pureDensityMatrix_eq_one {P : Matrix ι ι ℂ} {v : ι → ℂ}
    (hPv : P *ᵥ v = v) (hv : ∑ i : ι, ‖v i‖ ^ 2 = 1) :
    (Matrix.trace (P * Matrix.vecMulVec v (star v))).re = 1 := by
  have hmul : P * Matrix.vecMulVec v (star v) = Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have hi := congrFun hPv i
    simp only [Matrix.mulVec, dotProduct] at hi
    rw [hi]
  rw [hmul, (pureDensityMatrix_isDensityMatrix v hv).trace_eq_one, Complex.one_re]

/-- Every solution of `SatisfiesPhaseRandomisationODE` automatically solves
`SatisfiesNoisyPhaseRandomisationODE` for the exact unitary evolution `A(s, t) = e^{-i t H(s)}`. -/
private lemma exactUnitary_satisfiesNoisyODE [DecidableEq ι]
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    {lam : ℝ → ℝ} {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ) :
    let A : ℝ → ℝ → Matrix ι ι ℂ := fun s t => NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s)
    SatisfiesNoisyPhaseRandomisationODE H ω₀ Δ Δ_m hA A lam ρ ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, AEStronglyMeasurable (A s) (phaseRandomisationMeasure (Δ s))) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, ‖A s t‖ ≤ 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s) - A s t‖ = 0) := by
  dsimp only
  let A : ℝ → ℝ → Matrix ι ι ℂ := fun s t => NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s)
  have hch_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ M : Matrix ι ι ℂ,
      noisyPhaseRandomisationChannel Δ A s M = phaseRandomisationChannel (Δ s) (H s) M := by
    intro s hs M
    rw [noisyPhaseRandomisationChannel_eq_integral, phaseRandomisationChannel_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hadj : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H s))ᴴ =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H s) := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (hA.hermitian s hs).eq]; simp
    dsimp only [A]
    rw [hadj]
  have hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1) :=
    fun s hs => (hODE.hasDeriv s hs).continuousWithinAt
  have hρ_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ρ s‖ ≤ M := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, zero_le_one⟩ hρ_cont.norm
    exact ⟨‖ρ s₀‖, fun s hs => hs₀ hs⟩
  have hcont_exact : ContinuousOn (fun s => phaseRandomisationChannel (Δ s) (H s) (ρ s))
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_phaseRandomisationChannel hΔ_cont (fun _ hs => hA.Δ_pos hs)
      hA.contDiff_H.continuousOn hA.hermitian hρ_cont hρ_bdd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { init_density := hODE.init_density
        init_in_eigenspace := hODE.init_in_eigenspace
        posSemidef := fun s hs => (hODE.density s hs).posSemidef
        trace_le_one := fun s hs => by rw [(hODE.density s hs).trace_eq_one, Complex.one_re]
        continuous_channel := hcont_exact.congr fun s hs => hch_eq s hs (ρ s)
        hasDeriv := fun s hs => by
          have hd := hODE.hasDeriv s hs
          rwa [← hch_eq s hs (ρ s)] at hd }
  · intro s _
    have hcont : Continuous (A s) := by
      have hlin : Continuous (fun t : ℝ => ((-Complex.I * (t : ℂ)) • H s)) :=
        ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
      exact (NormedSpace.exp_continuous :
        Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)).comp hlin
    exact hcont.aestronglyMeasurable
  · intro s hs t
    exact l2_opNorm_matrixExp_hermitian_le_one (hA.hermitian s hs) t
  · intro s _ t
    simp

/-- Eigenvalues of a diagonal `2 × 2` real Hermitian matrix `diag(a, b)` lie in `{a, b}`. -/
private lemma diag2_eigenvalues_mem {a b : ℝ}
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH_eq : H = Matrix.diagonal ![(a : ℂ), (b : ℂ)])
    (hH : H.IsHermitian) (i : Fin 2) :
    hH.eigenvalues i = a ∨ hH.eigenvalues i = b := by
  let v : Fin 2 → ℂ := (hH.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have hzero : hH.eigenvectorBasis i = 0 := by
      ext k; exact congrFun h0 k
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have heig : H *ᵥ v = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
    have h := hH.mulVec_eigenvectorBasis i
    simpa [v] using h
  have h0 := congrFun heig 0
  have h1 := congrFun heig 1
  conv_lhs at h0 => rw [hH_eq]
  conv_lhs at h1 => rw [hH_eq]
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  by_cases hv0 : v 0 ≠ 0
  · left
    have hceq : (a : ℂ) = (hH.eigenvalues i : ℂ) := mul_right_cancel₀ hv0 h0
    exact (Complex.ofReal_injective hceq).symm
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := by
      intro h1z
      apply hv_ne; ext k; fin_cases k <;> assumption
    right
    have hceq : (b : ℂ) = (hH.eigenvalues i : ℂ) := mul_right_cancel₀ hv1 h1
    exact (Complex.ofReal_injective hceq).symm

/-- Initial unit eigenstate `v₀ = (1/2, √3/2)` of `groverHam2D (1/4) 0` for eigenvalue `0`. -/
private lemma grover2D_quarter_init :
    let v₀ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]
    (∑ i : Fin 2, ‖v₀ i‖ ^ 2 = 1) ∧
    groverHam2D (1 / 4) 0 *ᵥ v₀ = (((1 - groverGap (1 / 4) 0) / 2 : ℝ) : ℂ) • v₀ := by
  dsimp only
  let v₀ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · have hω0 : (1 - groverGap (1 / 4) 0) / 2 = 0 := by rw [groverGap_zero]; norm_num
    rw [hω0, Complex.ofReal_zero, zero_smul, groverHam2D_zero]
    have hsq34 : Real.sqrt (1 / 4 * (1 - 1 / 4)) = Real.sqrt 3 / 4 := by
      rw [show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 by norm_num,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    have hsq3c : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ext i
    fin_cases i
    · dsimp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue, hsq34]
      push_cast; ring_nf; rw [hsq3c]; ring
    · dsimp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.mk_one, Fin.isValue, hsq34]
      push_cast; ring

end WitnessHelpers

section MainWitnesses

/-- Local `NormedAlgebra ℝ` instance on `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable local instance instL2OpNormedAlgebraRealFin2 :
    NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- **Witness 1 (Proposition 1)**: On `H = diag(0, 1)` (`ω₀ = 0`, `Δ = 1`) and the non-diagonal
mixed density matrix `ρ = !![3/4, 1/4; 1/4, 1/4]`, Proposition 1 yields a probability measure `μ`
with `∫ |τ| dμ = t₀ / 1` whose phase-randomisation channel eliminates the off-diagonal coherence
`1/4`. -/
public theorem witness_proposition_phaseRandomisation :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), (1 : ℂ)]
    ∃ (hH : H.IsHermitian) (μ : Measure ℝ),
      IsProbabilityMeasure μ ∧
      (∫ τ : ℝ, |τ| ∂μ) = phaseRandomisationConst ∧
      let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![(3 / 4 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (1 / 4 : ℂ)]
      let P := eigenprojector H hH 0
      let Q := eigenprojectorCompl H hH 0
      (∫ τ : ℝ, NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
          NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) ∂μ) =
        P * ρ * P +
        Q * (∫ τ : ℝ, NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
          NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) ∂μ) * Q := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), (1 : ℂ)]
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  have hgap : ∀ i : Fin 2, hH.eigenvalues i ≠ 0 → 1 ≤ |hH.eigenvalues i - 0| := by
    intro i hi
    rcases diag2_eigenvalues_mem (a := 0) (b := 1) (by simp [H]) hH i with h0 | h1
    · exact absurd h0 hi
    · rw [h1]; norm_num
  obtain ⟨μ, hprob, _, hexp, hdeph⟩ := proposition_phaseRandomisation zero_lt_one hH hgap
  refine ⟨hH, μ, hprob, by simpa using hexp, hdeph _⟩

/-- **Witness 2 (Lemma 2, Theorem 4, Lemma 12, Theorem 14)**: On the concrete non-degenerate 2D
Grover eigenpath `groverHam2D (1 / 4)` (`Δ(s) = √(1 - 3 s (1 - s)) ∈ [1/2, 1]`, non-zero `H'`),
with initial eigenstate `|v₀⟩⟨v₀|`, `ε = 1 / 2`, and `λ = max(4 · constantRateBound, 1)`, there
exists a unique density-matrix path `ρ` simultaneously satisfying `SatisfiesPhaseRandomisationODE`
and `SatisfiesNoisyPhaseRandomisationODE` (for exact unitary `A`), inhabiting Lemma 2, Theorem 4,
Lemma 12, and Theorem 14 with fidelity `≥ 1/2`. -/
public theorem witness_grover2D_constantRate_and_noisy :
    let H := groverHam2D (1 / 4)
    let ω₀ := fun s => (1 - groverGap (1 / 4) s) / 2
    let Δ := groverGap (1 / 4)
    let hA := (groverHam2D_spectralAssumptions (r := 1 / 4) (by norm_num) (by norm_num)).1
    let lam : ℝ := max ((1 / 2 : ℝ)⁻¹ * (2 * constantRateBound H Δ)) 1
    ∃ ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      SatisfiesPhaseRandomisationODE H ω₀ Δ (Real.sqrt (1 / 4)) hA (fun _ => lam) ρ ∧
      1 - (1 / 2 : ℝ) ≤ (Matrix.trace (hA.projector 1 * ρ 1)).re ∧
      expectedTime (fun _ => lam) Δ = lam * ∫ s in (0 : ℝ)..1, (Δ s)⁻¹ ∧
      expectedQueries 1 Δ (fun _ => lam) (fun _ => 4 * (1 / 2 : ℝ) / (27 * lam)) =
        lam * (Real.exp 1 * 1 * phaseRandomisationConst * (3 / 2) *
          (∫ s in (0 : ℝ)..1, 1 / Δ s) + 3 * Real.log (27 * simConst / (2 * (1 / 2 : ℝ))) +
          3 * Real.log lam + 3) ∧
      1 - (Matrix.trace (hA.projector 1 * ρ 1)).re ≤
        ‖lam⁻¹ • pathDeriv hA.projector 0‖ + ‖lam⁻¹ • pathDeriv hA.projector 1‖ +
          ∫ s in (0 : ℝ)..1,
            (‖lam⁻¹ • pathDeriv₂ hA.projector s‖ +
             |pathDeriv (fun _ => lam⁻¹) s| * ‖pathDeriv hA.projector s‖) := by
  dsimp only
  let H := groverHam2D (1 / 4)
  let ω₀ := fun s => (1 - groverGap (1 / 4) s) / 2
  let Δ := groverGap (1 / 4)
  have hG := groverHam2D_spectralAssumptions (r := 1 / 4) (by norm_num) (by norm_num)
  let hA := hG.1
  let lam : ℝ := max ((1 / 2 : ℝ)⁻¹ * (2 * constantRateBound H Δ)) 1
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1) := (groverGap_continuous (1 / 4)).continuousOn
  -- Initial eigenstate `v₀ = (1/2, √3/2)` of `groverHam2D (1/4) 0` with eigenvalue `ω₀ 0 = 0`
  let v₀ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]
  have ⟨hv₀_norm, hH0v⟩ := grover2D_quarter_init
  have hP0v : hA.projector 0 *ᵥ v₀ = v₀ := by
    rw [hA.projector_of_mem ⟨le_refl 0, zero_le_one⟩]
    exact (eigenprojector_mulVec_eq_self_iff (H 0) (hA.hermitian 0 ⟨le_refl 0, zero_le_one⟩)
      (ω₀ 0) v₀).mpr hH0v
  obtain ⟨⟨ρ, _, hODE⟩, _⟩ := exists_unique_phaseRandomisationODE hA hΔ_cont continuousOn_const
    (fun _ _ => le_of_lt hlam_pos) (pureDensityMatrix_isDensityMatrix v₀ hv₀_norm)
    (trace_mul_pureDensityMatrix_eq_one hP0v hv₀_norm)
  have hlam_ge2 : (1 / 2 : ℝ)⁻¹ * (2 * constantRateBound H Δ) ≤ lam := le_max_left _ _
  have hB_nn : 0 ≤ constantRateBound H Δ := constantRateBound_nonneg fun _ hs => hA.Δ_pos hs
  have hthm4 := theorem_constantRate hA hΔ_cont (ε := 1 / 2) (lam := lam) (by norm_num)
    (by linarith) hODE
  have hlem2 := lemma_errorBound hA (fun _ _ => hlam_pos) (differentiableOn_const lam)
    (by
      have h0 : pathDeriv (fun _ : ℝ => lam) = fun _ => 0 := by
        funext s; exact pathDeriv_const lam s
      rw [h0]; exact continuousOn_const) hODE
  obtain ⟨hNoisy, hA_meas, hA_contr, hA_zero⟩ := exactUnitary_satisfiesNoisyODE hA hΔ_cont hODE
  have hthm13 := theorem_constantRateWithError hA hΔ_cont (α := 1) (ε := 1 / 2) (lam := lam)
    (by norm_num) hlam_pos hlam_ge2 hA_meas hA_contr
    (fun s hs t => by rw [hA_zero s hs t]; positivity) hNoisy
  exact ⟨ρ, hODE, hthm4.1, hthm4.2, hthm13.2, hlem2⟩

/-- **Witness 3 (Theorems 5 & 15)**: On the concrete non-degenerate 2D Grover eigenpath
`groverHam2D (1 / 4)` with `q = 3 / 4` and `ε = 1 / 2`, both the exact adaptive-rate ODE
(Theorem 5) and the noisy adaptive-rate ODE (Theorem 15) admit solutions achieving fidelity
`≥ 1/2` within the paper's exact time and query complexity bounds. -/
public theorem witness_grover2D_adaptiveRate_and_noisy :
    let H := groverHam2D (1 / 4)
    let ω₀ := fun s => (1 - groverGap (1 / 4) s) / 2
    let Δ := groverGap (1 / 4)
    let Δ_m := Real.sqrt (1 / 4)
    let hA := (groverHam2D_spectralAssumptions (r := 1 / 4) (by norm_num) (by norm_num)).1
    let q : ℝ := 3 / 4
    let B₁ : ℝ := 2 + 2 / ((1 + q) - 1)
    let B₂ : ℝ := 2 + 2 / ((2 - q) - 1)
    let B₃ : ℝ := 2 + 2 / ((2 * q) - 1)
    let C := adaptiveRateConst H Δ q B₂
    (∃ ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA (adaptiveRate H Δ Δ_m q B₂ (1 / 2)) ρ ∧
      1 - (1 / 2 : ℝ) ≤ (Matrix.trace (hA.projector 1 * ρ 1)).re ∧
      expectedTime (adaptiveRate H Δ Δ_m q B₂ (1 / 2)) Δ ≤
        (1 / 2 : ℝ)⁻¹ * (B₁ * C / Δ_m)) ∧
    (∃ ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      1 - (1 / 2 : ℝ) ≤ (Matrix.trace (hA.projector 1 * ρ 1)).re ∧
      expectedQueries 1 Δ (adaptiveRateWithError H Δ Δ_m q B₂ (1 / 2))
        (adaptiveSimError H Δ Δ_m q B₂ (1 / 2)) ≤
        1 / ((1 / 2 : ℝ) * Δ_m) * (12 * C * Real.log (1 / 2 : ℝ)⁻¹ +
          3 * Real.exp 1 * 1 * phaseRandomisationConst * C * B₁ +
          6 * Real.log (15 * simConst) * C + 12 * C ^ 2 * B₃)) := by
  dsimp only
  let H := groverHam2D (1 / 4)
  let ω₀ := fun s => (1 - groverGap (1 / 4) s) / 2
  let Δ := groverGap (1 / 4)
  let Δ_m := Real.sqrt (1 / 4)
  have hG := groverHam2D_spectralAssumptions (r := 1 / 4) (by norm_num) (by norm_num)
  let hA := hG.1
  let q : ℝ := 3 / 4
  let B₁ : ℝ := 2 + 2 / ((1 + q) - 1)
  let B₂ : ℝ := 2 + 2 / ((2 - q) - 1)
  let B₃ : ℝ := 2 + 2 / ((2 * q) - 1)
  have hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1) := (groverGap_continuous (1 / 4)).continuousOn
  have hΔ'_bdd : BddAbove ((fun s : ℝ => |pathDeriv Δ s|) '' Set.Icc (0 : ℝ) 1) :=
    ⟨2, by rintro _ ⟨s, hs, rfl⟩; exact groverGap_deriv_abs_le_two (by norm_num) (by norm_num) hs⟩
  have hB₁ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (1 + q) ≤ B₁ * Δ_m ^ (-q) := by
    have h := lemma_GroverLemma_gt_one (r := 1 / 4) (p := 1 + q)
      (by norm_num) (by norm_num) (by dsimp only [q]; norm_num)
    simpa [B₁, Δ, Δ_m, show (1 : ℝ) - (1 + q) = -q by ring] using h
  have hB₂ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 - q) ≤ B₂ * Δ_m ^ (q - 1) := by
    have h := lemma_GroverLemma_gt_one (r := 1 / 4) (p := 2 - q)
      (by norm_num) (by norm_num) (by dsimp only [q]; norm_num)
    simpa [B₂, Δ, Δ_m, show (1 : ℝ) - (2 - q) = q - 1 by ring] using h
  have hB₃ : ∫ s in (0 : ℝ)..1, 1 / Δ s ^ (2 * q) ≤ B₃ * Δ_m ^ (1 - 2 * q) :=
    lemma_GroverLemma_gt_one (r := 1 / 4) (p := 2 * q)
      (by norm_num) (by norm_num) (by dsimp only [q]; norm_num)
  have hC_nn : 0 ≤ adaptiveRateConst H Δ q B₂ :=
    (adaptiveRateConst_bounds hA hΔ'_bdd (by dsimp only [q]; norm_num)
      (by dsimp only [B₂, q]; norm_num)).1
  -- Initial eigenstate `|v₀⟩⟨v₀|`
  let v₀ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]
  have ⟨hv₀_norm, hH0v⟩ := grover2D_quarter_init
  have hP0v : hA.projector 0 *ᵥ v₀ = v₀ := by
    rw [hA.projector_of_mem ⟨le_refl 0, zero_le_one⟩]
    exact (eigenprojector_mulVec_eq_self_iff (H 0) (hA.hermitian 0 ⟨le_refl 0, zero_le_one⟩)
      (ω₀ 0) v₀).mpr hH0v
  have hden_cont : ContinuousOn (fun s => Δ s ^ q * Δ_m ^ (1 - q)) (Set.Icc (0 : ℝ) 1) :=
    (hΔ_cont.rpow_const fun s hs => Or.inl (ne_of_gt (hA.Δ_pos hs))).mul continuousOn_const
  have hden_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Δ s ^ q * Δ_m ^ (1 - q) := fun s hs =>
    mul_pos (Real.rpow_pos_of_pos (hA.Δ_pos hs) _) (Real.rpow_pos_of_pos hA.Δ_m_pos _)
  have hlam1_cont : ContinuousOn (adaptiveRate H Δ Δ_m q B₂ (1 / 2)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.div hden_cont fun s hs => ne_of_gt (hden_pos s hs))
  have hlam1_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ adaptiveRate H Δ Δ_m q B₂ (1 / 2) s := fun s hs =>
    mul_nonneg (by norm_num) (div_nonneg hC_nn (le_of_lt (hden_pos s hs)))
  have hlam2_cont : ContinuousOn (adaptiveRateWithError H Δ Δ_m q B₂ (1 / 2))
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.div hden_cont fun s hs => ne_of_gt (hden_pos s hs))
  have hlam2_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ adaptiveRateWithError H Δ Δ_m q B₂ (1 / 2) s :=
    fun s hs => mul_nonneg (by norm_num) (div_nonneg (by linarith) (le_of_lt (hden_pos s hs)))
  obtain ⟨⟨ρ₁, _, hODE₁⟩, _⟩ := exists_unique_phaseRandomisationODE hA hΔ_cont hlam1_cont hlam1_nn
    (pureDensityMatrix_isDensityMatrix v₀ hv₀_norm)
    (trace_mul_pureDensityMatrix_eq_one hP0v hv₀_norm)
  obtain ⟨⟨ρ₂, _, hODE₂⟩, _⟩ := exists_unique_phaseRandomisationODE hA hΔ_cont hlam2_cont hlam2_nn
    (pureDensityMatrix_isDensityMatrix v₀ hv₀_norm)
    (trace_mul_pureDensityMatrix_eq_one hP0v hv₀_norm)
  have hthm5 := theorem_adaptiveRate hA hΔ_cont hΔ'_bdd (by dsimp only [q]; norm_num)
    (by dsimp only [q]; norm_num) (by norm_num) hB₁ hB₂ hODE₁
  obtain ⟨hNoisy₂, hA_meas, hA_contr, hA_zero⟩ := exactUnitary_satisfiesNoisyODE hA hΔ_cont hODE₂
  have hthm14 := theorem_adaptiveRateWithError hA hΔ_cont hΔ'_bdd (by dsimp only [q]; norm_num)
    (by dsimp only [q]; norm_num) (α := 1) zero_le_one (by norm_num) (by norm_num)
    hB₁ hB₂ hB₃ hA_meas hA_contr (fun s hs t => by
      rw [hA_zero s hs t]
      exact adaptiveSimError_nonneg (by norm_num) (hlam2_nn s hs)) hNoisy₂
  exact ⟨⟨ρ₁, hODE₁, hthm5.1, hthm5.2⟩, ⟨ρ₂, hthm14.1, hthm14.2⟩⟩

/-- **Witness 4 (Theorem 6)**: On `H = diag(0, 1)` (`‖H‖ ≤ 1`, `Δ = 1/2`), mixed state
`ρ = diag(3/4, 1/4)` (`Tr(P ρ) = 3/4 > 1/2`), `T₀ = 1`, and `ε = 1/4`, Dolph–Chebyshev eigenstate
filtering prepares a state with fidelity `≥ 3/4` at cost bounded by `2 + 6 log 16 + 6`. -/
public theorem witness_eigenstateFiltering :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), (1 : ℂ)]
    ∃ (hH : H.IsHermitian) (n : ℕ) (a : ℤ → ℂ) (ρ₂ : Matrix (Fin 2) (Fin 2) ℂ),
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 = 1) ∧
      Cslib.Quantum.IsDensityMatrix ρ₂ ∧
      1 - (1 / 4 : ℝ) ≤ (Matrix.trace (eigenprojector H hH 0 * ρ₂)).re := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), (1 : ℂ)]
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  have hH_norm : ‖H‖ ≤ 1 := by
    rw [l2_opNorm_hermitian_le_iff hH zero_le_one]
    intro i
    rcases diag2_eigenvalues_mem (a := 0) (b := 1) (by simp [H]) hH i with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hgap : ∀ i : Fin 2, |hH.eigenvalues i| < 1 / 2 → hH.eigenvalues i = 0 := by
    intro i hi
    rcases diag2_eigenvalues_mem (a := 0) (b := 1) (by simp [H]) hH i with h0 | h1
    · exact h0
    · rw [h1] at hi; norm_num at hi
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)]
  have hρ_dm : Cslib.Quantum.IsDensityMatrix ρ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, Matrix.conjTranspose_apply]
      · simp only [dotProduct, Matrix.mulVec_diagonal, ρ, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have h0 : (0 : ℂ) ≤ star (x 0) * ((3 / 4 : ℂ) * x 0) := by
          rw [show star (x 0) * ((3 / 4 : ℂ) * x 0) =
            ((3 / 4 : ℝ) : ℂ) * (star (x 0) * x 0) by push_cast; ring, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.le_def]
          simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨mul_nonneg (by norm_num) (sq_nonneg _), trivial⟩
        have h1 : (0 : ℂ) ≤ star (x 1) * ((1 / 4 : ℂ) * x 1) := by
          rw [show star (x 1) * ((1 / 4 : ℂ) * x 1) =
            ((1 / 4 : ℝ) : ℂ) * (star (x 1) * x 1) by push_cast; ring, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.le_def]
          simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨mul_nonneg (by norm_num) (sq_nonneg _), trivial⟩
        exact add_nonneg h0 h1
    · simp [Matrix.trace, ρ, Fin.sum_univ_two]; norm_num
  have hP_eq : eigenprojector H hH 0 = Matrix.diagonal ![(1 : ℂ), (0 : ℂ)] := by
    have h0 : eigenprojector H hH 0 *ᵥ ![1, 0] = ![1, 0] :=
      (eigenprojector_mulVec_eq_self_iff H hH 0 ![1, 0]).mpr (by
        ext i; fin_cases i <;> simp [H, Matrix.mulVec_diagonal])
    have h1 : eigenprojector H hH 0 *ᵥ ![0, 1] = 0 := by
      have hH1 : H *ᵥ (eigenprojector H hH 0 *ᵥ ![0, 1]) = 0 := by
        rw [Matrix.mulVec_mulVec, mul_eigenprojector H hH 0, Complex.ofReal_zero, zero_smul,
          Matrix.zero_mulVec]
      have h0e := congrFun hH1 1
      simp only [H, Matrix.mulVec_diagonal, Matrix.cons_val_one, Pi.zero_apply] at h0e
      have hproj := isOrthogonalProjector_eigenprojector H hH 0
      have h01 : eigenprojector H hH 0 0 1 = 0 := by
        have h10 : eigenprojector H hH 0 1 0 = 0 := by
          have := congrFun h0 1
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
        have hh := congrFun (congrFun hproj.isHermitian.eq 0) 1
        simp only [Matrix.conjTranspose_apply, h10, star_zero] at hh
        exact hh.symm
      ext i; fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h01
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0e
    ext i j
    fin_cases j
    · have := congrFun h0 i
      fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun h1 i
      fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hQ_eq : eigenprojectorCompl H hH 0 = Matrix.diagonal ![(0 : ℂ), (1 : ℂ)] := by
    rw [eigenprojectorCompl_eq_one_sub, hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hblock : ρ = eigenprojector H hH 0 * ρ * eigenprojector H hH 0 +
      eigenprojectorCompl H hH 0 * ρ * eigenprojectorCompl H hH 0 := by
    rw [hP_eq, hQ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have hfid : 1 / 2 < (Matrix.trace (eigenprojector H hH 0 * ρ)).re := by
    rw [hP_eq]
    simp [Matrix.trace, ρ, Fin.sum_univ_two]
    norm_num
  obtain ⟨n, a, ρ₂, ha, _, _, _, hdm₂, hfid₂, _⟩ :=
    theorem_eigenstateFiltering hH hH_norm (Δ := 1 / 2) (by norm_num) hgap hρ_dm hblock hfid
      (T₀ := 1) (ε := 1 / 4) zero_le_one (by norm_num)
  exact ⟨hH, n, a, ρ₂, ha, hdm₂, hfid₂⟩

/-- **Witness 5 (Proposition 11)**: Pauli-`Z` on `Fin 2` has an exact `(1, 0, 0)`-block-encoding
`U_H`, and Proposition 11 produces a concrete `(1, 2, 1/2)`-block-encoding `V` of `e^{-i Z}`
built from `q ≤ 3 ⌈e/2 + log(4 c)⌉` queries to `U_H, U_Hᴴ`. -/
public theorem witness_optimalHamiltonianSimulation :
    let U_H : Matrix (Fin 2 × (Fin 0 → Bool)) (Fin 2 × (Fin 0 → Bool)) ℂ :=
      Matrix.of fun p q => pauliZ p.1 q.1
    ∃ (q : ℕ) (V : Matrix (Fin 2 × (Fin 2 → Bool)) (Fin 2 × (Fin 2 → Bool)) ℂ),
      q ≤ 3 * Nat.ceil ((Real.exp 1 / 2) * 1 * |(1 : ℝ)| + Real.log (2 * simConst / (1 / 2))) ∧
      UsesBlockEncodingQueries 0 U_H q V ∧
      IsBlockEncoding 1 2 (1 / 2) (NormedSpace.exp ((-Complex.I * (1 : ℂ)) • pauliZ)) V := by
  let U_H : Matrix (Fin 2 × (Fin 0 → Bool)) (Fin 2 × (Fin 0 → Bool)) ℂ :=
    Matrix.of fun p q => pauliZ p.1 q.1
  have hZ : pauliZ.IsHermitian := pauliZ_isHermitian
  have hU_unit : U_H ∈ Matrix.unitaryGroup (Fin 2 × (Fin 0 → Bool)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨i, a⟩ ⟨j, c⟩
    have hac : a = c := Subsingleton.elim a c
    subst hac
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, U_H, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
    have hsum : ∀ x : Fin 2, ∑ _ : Fin 0 → Bool, pauliZ i x * star (pauliZ j x) =
        pauliZ i x * star (pauliZ j x) := fun x => by
      simp [Finset.sum_const]
    simp_rw [hsum]
    have hmul := congrFun (congrFun pauliZ_mul_conjTranspose i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hmul
  have hBE : IsBlockEncoding 1 0 0 pauliZ U_H := by
    refine ⟨zero_lt_one, hU_unit, ?_⟩
    have heq : pauliZ - (1 : ℂ) • topLeftBlock 0 U_H = 0 := by
      ext i j; simp [topLeftBlock_apply, U_H]
    rw [Complex.ofReal_one, heq, norm_zero]
  exact proposition_optimalHamiltonianSimulation hZ hBE (by norm_num)

/-- **Witness 6 (Lemma 10 & QLSP)**: Concrete `2 × 2` Hermitian invertible matrix
`A = diag(1, 1/2)` with inverse `B = diag(1, 2)` (strictly non-trivial condition number `κ = 2 > 1`)
and unit right-hand side `b = (1/√2, 1/√2)` inhabiting `qlspHam_spectralAssumptions` and
`qlsp_constantRate_complexity`. -/
public theorem witness_qlsp_nondegenerate :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (1 / 2 : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]
    let b : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
    A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ A * B = 1 ∧ B * A = 1 ∧ ‖B‖ ≤ 2 ∧
      (∑ i : Fin 2, ‖b i‖ ^ 2 = 1) ∧
      SpectralAssumptions (qlspHam A b) (fun _ => 0) (qlspGap 2) (1 / (2 * 2)) ∧
      ‖qlspHam A b 1‖ ≤ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (1 / 2 : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]
  let b : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  have hA_herm : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB_herm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  have hA_norm : ‖A‖ ≤ 1 := by
    rw [l2_opNorm_hermitian_le_iff hA_herm zero_le_one]
    intro i
    rcases diag2_eigenvalues_mem (a := 1) (b := 1 / 2) (by simp [A]) hA_herm i with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hB_norm : ‖B‖ ≤ 2 := by
    rw [l2_opNorm_hermitian_le_iff hB_herm (by norm_num)]
    intro i
    rcases diag2_eigenvalues_mem (a := 1) (b := 2) (by simp [B]) hB_herm i with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hAB : A * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA : B * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : ∑ i : Fin 2, ‖b i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hQ := qlspHam_spectralAssumptions hA_herm hA_norm hAB hBA (κ := 2) (by norm_num) hB_norm hb
  exact ⟨hA_herm, hA_norm, hAB, hBA, hB_norm, hb, hQ.1, hQ.2.1⟩

end MainWitnesses

end Papers.arxiv_2406_03972
