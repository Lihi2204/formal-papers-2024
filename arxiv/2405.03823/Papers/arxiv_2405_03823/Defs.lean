module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Lotito, Miriam Aquaro, Chiara
   Marullo, "Learning in Associative Networks through Pavlovian Dynamics", arXiv:2405.03823
   (v3), https://arxiv.org/abs/2405.03823. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Pavlovian Neural-Synaptic Dynamics: Core Definitions and Canonical Carriers

Core mathematical objects and operators for the statistical mechanics, continuous and discrete
Pavlovian learning dynamics, Hebbian kernels, dreaming prescription, and retrieval observables in
Lotito–Aquaro–Marullo, *Learning in Associative Networks through Pavlovian Dynamics*
(`arXiv:2405.03823v3`), built on `ProbabilityTheory.isingSpin`, `isingHamiltonian`,
`latticeGibbsMeasure`, `Matrix.frobeniusNormedAddCommGroup`, `CFC.sqrt`, and `Real.tanh`.

## Main declarations
- `Papers.arxiv_2405_03823.UpperPair`: ordered off-diagonal index pairs `i < j` in `Fin N`.
- `Papers.arxiv_2405_03823.IsCouplingMatrix`, `rademacherCoupling`: symmetric zero-diagonal
  synaptic coupling matrices and their Rademacher `±1` realizations.
- `Papers.arxiv_2405_03823.pavlovHamiltonian`, `quenchedPartition`, `annealedPartition`,
  `annealedGibbsMeasure`, `annealedExpect`, `quenchedExpect`: 2-point neuron-synapse Hamiltonian,
  source-augmented partition functions, and Boltzmann–Gibbs expectations.
- `Papers.arxiv_2405_03823.pavlovTransitionKernel`: synchronous master-equation transition
  kernel (and `allPairsTransitionKernel` recording the literal unguarded all-pairs expression).
- `Papers.arxiv_2405_03823.pavlovNeuronRhs`, `pavlovSynapseRhs`, `discreteNeuronStep`,
  `discreteSynapseStep`, `discreteSynapseSeq`: continuous ODE right-hand sides and discrete
  Pavlovian update operators.
- `Papers.arxiv_2405_03823.hebbKernel`, `weightedHebbKernel`, `normalizedFrobeniusNorm`,
  `fluctuationMatrix`: Hebbian kernels and steady-state fluctuation norm.
- `Papers.arxiv_2405_03823.patternCorrelationMatrix`, `dreamingKernel`, `rotatedPattern`,
  `dreamingTotalField`, `dreamingNormFactor`, `dreamingSynapseStep`: Kanter–Sompolinsky
  dreaming projector and normalized field dynamics.
- `Papers.arxiv_2405_03823.mixedHebbKernel`, `familyMixedHebbKernel`, `mattisMagnetization`,
  `powerLawNormConst`, `powerLawProb`, `powerLawHebbKernel`: heterogeneous family and power-law
  Hebbian kernels and Mattis magnetization.

## Source correspondence
In `Arxiv-NEURCOMP-D-24-00105-Source.tex` (`arXiv:2405.03823v3`):
- Sec. 2 (Eqs. (1)–(5), (9)–(10)): Hamiltonian, Rademacher couplings, partition functions, ODEs.
- Sec. 3 (Eqs. (12), (16)–(17), (24), (32)): discrete updates, Hebbian kernels, fluctuation matrix,
  normalized Frobenius norm.
- Sec. 4 (Eqs. (34)–(37)): pattern correlation matrix, dreaming kernel, rotated patterns,
  normalized total field.
- Sec. 5 (Eqs. (38)–(42)): multi-family and power-law kernels, Mattis magnetization.
- App. A and App. B: master-equation kernel and quenched source-augmented partition function.

Localized formula and index discrepancies in `arXiv:2405.03823v3` (lines 316, 503, 669/686, and
775/788/811/817) together with their formal counterexamples and repairs are documented in
`README.md#formalization-notes` and proved in the downstream modules.
-/

namespace Papers.arxiv_2405_03823

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

public section

noncomputable section

/-- Ordered strictly upper-triangular index pairs `(i, j)` with `i < j` in `Fin N`, indexing
independent pairwise synaptic couplings. -/
abbrev UpperPair (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

section CouplingMatrices

/-- A real `N × N` matrix `J` belongs to the synaptic coupling space if it is symmetric and has
zero diagonal entries (`J i i = 0`). -/
def IsCouplingMatrix {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  J.IsSymm ∧ ∀ i : Fin N, J i i = 0

/-- Definitional unfolding of `IsCouplingMatrix`. -/
theorem isCouplingMatrix_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) :
    IsCouplingMatrix J = (J.IsSymm ∧ ∀ i : Fin N, J i i = 0) := by
  rfl

/-- Characterization of `IsCouplingMatrix J` by symmetry and zero diagonal. -/
@[simp, grind =] theorem isCouplingMatrix_iff {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} :
    IsCouplingMatrix J ↔ J.IsSymm ∧ ∀ i : Fin N, J i i = 0 := by
  rfl

/-- Symmetry entry equality for a coupling matrix `J`. -/
theorem IsCouplingMatrix.apply_comm {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : IsCouplingMatrix J) (i j : Fin N) : J i j = J j i :=
  congrFun (congrFun hJ.1 j) i

/-- Zero-diagonal property for a coupling matrix `J`. -/
theorem IsCouplingMatrix.diag_zero {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : IsCouplingMatrix J) (i : Fin N) : J i i = 0 :=
  hJ.2 i

/-- Symmetric zero-diagonal coupling matrix realized from Boolean Rademacher signs
`c : UpperPair N → Bool`, setting `J_{ij} = J_{ji} = isingSpin (c (i, j))` for `i < j` and
`J_{ii} = 0`. -/
def rademacherCoupling {N : ℕ} (c : UpperPair N → Bool) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if hlt : i < j then isingSpin (c ⟨(i, j), hlt⟩)
    else if hgt : j < i then isingSpin (c ⟨(j, i), hgt⟩)
    else 0

/-- Definitional unfolding of `rademacherCoupling`. -/
theorem rademacherCoupling_def {N : ℕ} (c : UpperPair N → Bool) :
    rademacherCoupling c = Matrix.of fun i j ↦
      if hlt : i < j then isingSpin (c ⟨(i, j), hlt⟩)
      else if hgt : j < i then isingSpin (c ⟨(j, i), hgt⟩)
      else 0 := by
  rfl

/-- Evaluation of `rademacherCoupling` on an upper-triangular entry `i < j`. -/
@[simp, grind =] theorem rademacherCoupling_apply_lt {N : ℕ} (c : UpperPair N → Bool)
    {i j : Fin N} (hij : i < j) :
    rademacherCoupling c i j = isingSpin (c ⟨(i, j), hij⟩) := by
  simp [rademacherCoupling, hij]

/-- Evaluation of `rademacherCoupling` on a lower-triangular entry `j < i`. -/
@[simp, grind =] theorem rademacherCoupling_apply_gt {N : ℕ} (c : UpperPair N → Bool)
    {i j : Fin N} (hji : j < i) :
    rademacherCoupling c i j = isingSpin (c ⟨(j, i), hji⟩) := by
  simp [rademacherCoupling, not_lt_of_gt hji, hji]

/-- Evaluation of `rademacherCoupling` on the diagonal `i = j`. -/
@[simp, grind =] theorem rademacherCoupling_apply_diag {N : ℕ} (c : UpperPair N → Bool)
    (i : Fin N) : rademacherCoupling c i i = 0 := by
  simp [rademacherCoupling]

/-- Every Rademacher coupling realization satisfies `IsCouplingMatrix`. -/
theorem isCouplingMatrix_rademacherCoupling {N : ℕ} (c : UpperPair N → Bool) :
    IsCouplingMatrix (rademacherCoupling c) := by
  refine ⟨?_, fun i ↦ rademacherCoupling_apply_diag c i⟩
  ext i j
  simp only [Matrix.transpose_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

/-- Every off-diagonal entry of a Rademacher coupling matrix squares to `1`. -/
theorem rademacherCoupling_sq_eq_one {N : ℕ} (c : UpperPair N → Bool) {i j : Fin N}
    (hij : i ≠ j) : (rademacherCoupling c i j) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp [h]
  · simp [h]

/-- Positive witness of a nontrivial `2 × 2` coupling matrix realizing `IsCouplingMatrix`. -/
theorem exists_nontrivial_isCouplingMatrix :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ), IsCouplingMatrix J ∧ J 0 1 ≠ 0 := by
  refine ⟨rademacherCoupling (fun _ ↦ true), isCouplingMatrix_rademacherCoupling _, ?_⟩
  have hlt : (0 : Fin 2) < 1 := by decide
  rw [rademacherCoupling_apply_lt _ hlt]
  simp

/-- Negative witness of a `2 × 2` matrix failing `IsCouplingMatrix` due to nonzero diagonal. -/
theorem exists_not_isCouplingMatrix :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ), ¬ IsCouplingMatrix J := by
  refine ⟨1, fun h ↦ ?_⟩
  have h00 := h.diag_zero 0
  simp at h00

end CouplingMatrices

section StatMechDefs

/-- Two-point neuron-synapse Hamiltonian
$H_N(\sigma, J) = -\frac{1}{2}\sum_{i, j} J_{ij} \sigma_i \sigma_j - u \sum_i h_i \sigma_i$,
defined directly via `ProbabilityTheory.isingHamiltonian`. -/
def pavlovHamiltonian {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (u : ℝ)
    (h : Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  isingHamiltonian J (u • h) σ

/-- Definitional unfolding of `pavlovHamiltonian`. -/
theorem pavlovHamiltonian_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (u : ℝ)
    (h : Fin N → ℝ) (σ : Fin N → Bool) :
    pavlovHamiltonian J u h σ = isingHamiltonian J (u • h) σ := by
  rfl

/-- Unnormalized quenched Boltzmann weight with neuron sources `t` and coupling sources `T`. -/
def quenchedSourceWeight {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → Bool) : ℝ :=
  Real.exp (-β * pavlovHamiltonian J u h σ + ∑ i : Fin N, t i * isingSpin (σ i) +
    ∑ p : UpperPair N, T p * J p.1.1 p.1.2)

/-- Definitional unfolding of `quenchedSourceWeight`. -/
theorem quenchedSourceWeight_def {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → Bool) :
    quenchedSourceWeight β u h t T J σ =
      Real.exp (-β * pavlovHamiltonian J u h σ + ∑ i : Fin N, t i * isingSpin (σ i) +
        ∑ p : UpperPair N, T p * J p.1.1 p.1.2) := by
  rfl

/-- Every quenched source weight is strictly positive. -/
theorem quenchedSourceWeight_pos {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → Bool) :
    0 < quenchedSourceWeight β u h t T J σ := by
  rw [quenchedSourceWeight_def]; exact Real.exp_pos _

/-- Quenched partition function `Z_N(β, t, T; J)` summing over binary neuron states. -/
def quenchedPartition {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) (J : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, quenchedSourceWeight β u h t T J σ

/-- Definitional unfolding of `quenchedPartition`. -/
theorem quenchedPartition_def {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) (J : Matrix (Fin N) (Fin N) ℝ) :
    quenchedPartition β u h t T J =
      ∑ σ : Fin N → Bool, quenchedSourceWeight β u h t T J σ := by
  rfl

/-- The quenched partition function is strictly positive for every `N`. -/
theorem quenchedPartition_pos {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) (J : Matrix (Fin N) (Fin N) ℝ) :
    0 < quenchedPartition β u h t T J := by
  rw [quenchedPartition_def]
  exact Finset.sum_pos (fun σ _ ↦ quenchedSourceWeight_pos β u h t T J σ) Finset.univ_nonempty

/-- Annealed partition function `Z_N(β, t, T)` summing jointly over binary neuron states and
Rademacher upper-triangular coupling realizations. -/
def annealedPartition {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) : ℝ :=
  ∑ c : UpperPair N → Bool, quenchedPartition β u h t T (rademacherCoupling c)

/-- Definitional unfolding of `annealedPartition`. -/
theorem annealedPartition_def {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) :
    annealedPartition β u h t T =
      ∑ c : UpperPair N → Bool, quenchedPartition β u h t T (rademacherCoupling c) := by
  rfl

/-- The annealed partition function is strictly positive for every `N`. -/
theorem annealedPartition_pos {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) :
    0 < annealedPartition β u h t T := by
  rw [annealedPartition_def]
  exact Finset.sum_pos (fun c _ ↦ quenchedPartition_pos β u h t T (rademacherCoupling c))
    Finset.univ_nonempty

/-- Joint unnormalized Boltzmann weight on `(σ, c)` under the Rademacher coupling prior. -/
def annealedGibbsWeight {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (ω : (Fin N → Bool) × (UpperPair N → Bool)) : ℝ :=
  Real.exp (-β * pavlovHamiltonian (rademacherCoupling ω.2) u h ω.1)

/-- Definitional unfolding of `annealedGibbsWeight`. -/
theorem annealedGibbsWeight_def {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (ω : (Fin N → Bool) × (UpperPair N → Bool)) :
    annealedGibbsWeight β u h ω =
      Real.exp (-β * pavlovHamiltonian (rademacherCoupling ω.2) u h ω.1) := by
  rfl

/-- Every annealed Boltzmann weight is strictly positive. -/
theorem annealedGibbsWeight_pos {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (ω : (Fin N → Bool) × (UpperPair N → Bool)) :
    0 < annealedGibbsWeight β u h ω := by
  rw [annealedGibbsWeight_def]; exact Real.exp_pos _

/-- Joint Boltzmann–Gibbs probability measure on neuron-synapse pairs `(σ, c)` built from
`latticeGibbsMeasure`. -/
def annealedGibbsMeasure {N : ℕ} (β u : ℝ) (h : Fin N → ℝ) :
    Measure ((Fin N → Bool) × (UpperPair N → Bool)) :=
  latticeGibbsMeasure (annealedGibbsWeight β u h)

/-- Definitional unfolding of `annealedGibbsMeasure`. -/
theorem annealedGibbsMeasure_def {N : ℕ} (β u : ℝ) (h : Fin N → ℝ) :
    annealedGibbsMeasure β u h = latticeGibbsMeasure (annealedGibbsWeight β u h) := by
  rfl

/-- The joint annealed Boltzmann–Gibbs measure is a probability measure. -/
instance instIsProbabilityMeasureAnnealedGibbsMeasure {N : ℕ} (β u : ℝ) (h : Fin N → ℝ) :
    IsProbabilityMeasure (annealedGibbsMeasure β u h) := by
  rw [annealedGibbsMeasure_def]
  exact isProbabilityMeasure_latticeGibbsMeasure
    (fun ω ↦ (annealedGibbsWeight_pos β u h ω).le)
    (Finset.sum_pos (fun ω _ ↦ annealedGibbsWeight_pos β u h ω) Finset.univ_nonempty)

/-- Joint Boltzmann–Gibbs expectation of an observable `f` on neuron-synapse configurations. -/
def annealedExpect {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (f : (Fin N → Bool) × (UpperPair N → Bool) → ℝ) : ℝ :=
  ∫ ω, f ω ∂annealedGibbsMeasure β u h

/-- Definitional unfolding of `annealedExpect`. -/
theorem annealedExpect_def {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (f : (Fin N → Bool) × (UpperPair N → Bool) → ℝ) :
    annealedExpect β u h f = ∫ ω, f ω ∂annealedGibbsMeasure β u h := by
  rfl

/-- Quenched Boltzmann–Gibbs expectation at fixed couplings `J`, via `isingExpect`. -/
def quenchedExpect {N : ℕ} (β u : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (h : Fin N → ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  isingExpect β J (u • h) f

/-- Definitional unfolding of `quenchedExpect`. -/
theorem quenchedExpect_def {N : ℕ} (β u : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (h : Fin N → ℝ) (f : (Fin N → Bool) → ℝ) :
    quenchedExpect β u J h f = isingExpect β J (u • h) f := by
  rfl

/-- Mean-field linearized quenched partition function around average spins `m : Fin N → ℝ` with
neuron source terms `t : Fin N → ℝ`. -/
def meanFieldQuenchedPartition {N : ℕ} (β u : ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (h t : Fin N → ℝ) (m : Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp
    (∑ i : Fin N, (β * (∑ j ∈ Finset.univ.erase i, J i j * m j + u * h i) + t i) *
      isingSpin (σ i))

/-- Definitional unfolding of `meanFieldQuenchedPartition`. -/
theorem meanFieldQuenchedPartition_def {N : ℕ} (β u : ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (h t : Fin N → ℝ) (m : Fin N → ℝ) :
    meanFieldQuenchedPartition β u J h t m = ∑ σ : Fin N → Bool, Real.exp
      (∑ i : Fin N, (β * (∑ j ∈ Finset.univ.erase i, J i j * m j + u * h i) + t i) *
        isingSpin (σ i)) := by
  rfl

/-- Strictly positive lower bound for `meanFieldQuenchedPartition`. -/
theorem meanFieldQuenchedPartition_pos {N : ℕ} (β u : ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (h t : Fin N → ℝ) (m : Fin N → ℝ) :
    0 < meanFieldQuenchedPartition β u J h t m := by
  rw [meanFieldQuenchedPartition_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

end StatMechDefs

section MasterEquationDefs

/-- Synchronous master-equation transition kernel over independent upper-triangular Rademacher
couplings `p : UpperPair N` and neurons `i : Fin N`. -/
def pavlovTransitionKernel {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' σ : Fin N → Bool) (c' c : UpperPair N → Bool) : ℝ :=
  (∏ p : UpperPair N,
    (1 / 2 : ℝ) * (1 + Real.tanh (β * isingSpin (c p) * isingSpin (σ' p.1.1) *
      isingSpin (σ' p.1.2)))) *
  (∏ i : Fin N,
    (1 / 2 : ℝ) * (1 + isingSpin (σ i) *
      Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) + β * h i)))

/-- Definitional unfolding of `pavlovTransitionKernel`. -/
theorem pavlovTransitionKernel_def {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' σ : Fin N → Bool) (c' c : UpperPair N → Bool) :
    pavlovTransitionKernel β h σ' σ c' c =
      (∏ p : UpperPair N,
        (1 / 2 : ℝ) * (1 + Real.tanh (β * isingSpin (c p) * isingSpin (σ' p.1.1) *
          isingSpin (σ' p.1.2)))) *
      (∏ i : Fin N,
        (1 / 2 : ℝ) * (1 + isingSpin (σ i) *
          Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) +
            β * h i))) := by
  rfl

/-- Literal all-pairs `(l, m) ∈ Fin N × Fin N` transition expression matching the unguarded
product notation in the source appendix (used to demonstrate non-normalization). -/
def allPairsTransitionKernel {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' σ : Fin N → Bool) (c' c : UpperPair N → Bool) : ℝ :=
  (∏ l : Fin N, ∏ m : Fin N,
    (1 / 2 : ℝ) * (1 + Real.tanh (β * rademacherCoupling c l m * isingSpin (σ' l) *
      isingSpin (σ' m)))) *
  (∏ i : Fin N,
    (1 / 2 : ℝ) * (1 + isingSpin (σ i) *
      Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) + β * h i)))

/-- Definitional unfolding of `allPairsTransitionKernel`. -/
theorem allPairsTransitionKernel_def {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' σ : Fin N → Bool) (c' c : UpperPair N → Bool) :
    allPairsTransitionKernel β h σ' σ c' c =
      (∏ l : Fin N, ∏ m : Fin N,
        (1 / 2 : ℝ) * (1 + Real.tanh (β * rademacherCoupling c l m * isingSpin (σ' l) *
          isingSpin (σ' m)))) *
      (∏ i : Fin N,
        (1 / 2 : ℝ) * (1 + isingSpin (σ i) *
          Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) +
            β * h i))) := by
  rfl

end MasterEquationDefs

section DynamicsDefs

/-- Continuous-time Pavlovian ODE right-hand side for neuron `i`. -/
def pavlovNeuronRhs {N : ℕ} (τ β u : ℝ) (h : Fin N → ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(1 / τ) * σ i +
    (1 / τ) * Real.tanh (β * (∑ j ∈ Finset.univ.erase i, J i j * σ j) + β * u * h i)

/-- Definitional unfolding of `pavlovNeuronRhs`. -/
theorem pavlovNeuronRhs_def {N : ℕ} (τ β u : ℝ) (h : Fin N → ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ) (i : Fin N) :
    pavlovNeuronRhs τ β u h J σ i =
      -(1 / τ) * σ i +
        (1 / τ) * Real.tanh (β * (∑ j ∈ Finset.univ.erase i, J i j * σ j) + β * u * h i) := by
  rfl

/-- Continuous-time Pavlovian ODE right-hand side for a synaptic entry `J_{ij}`. -/
def pavlovSynapseRhs (τ' β σᵢ σⱼ Jᵢⱼ : ℝ) : ℝ :=
  -(1 / τ') * Jᵢⱼ + (1 / τ') * (σᵢ * σⱼ * Real.tanh β)

/-- Definitional unfolding of `pavlovSynapseRhs`. -/
theorem pavlovSynapseRhs_def (τ' β σᵢ σⱼ Jᵢⱼ : ℝ) :
    pavlovSynapseRhs τ' β σᵢ σⱼ Jᵢⱼ = -(1 / τ') * Jᵢⱼ + (1 / τ') * (σᵢ * σⱼ * Real.tanh β) := by
  rfl

/-- Discrete-time Euler neuron update with general step `δt` and timescale `τ`. -/
def discreteNeuronEuler {N : ℕ} (δt τ β u : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (h : Fin N → ℝ) (σ : Fin N → ℝ) (i : Fin N) : ℝ :=
  σ i * (1 - δt / τ) +
    (δt / τ) * Real.tanh (β * (∑ j ∈ Finset.univ.erase i, J i j * σ j) + β * u * h i)

/-- Definitional unfolding of `discreteNeuronEuler`. -/
theorem discreteNeuronEuler_def {N : ℕ} (δt τ β u : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (h : Fin N → ℝ) (σ : Fin N → ℝ) (i : Fin N) :
    discreteNeuronEuler δt τ β u J h σ i =
      σ i * (1 - δt / τ) +
        (δt / τ) * Real.tanh (β * (∑ j ∈ Finset.univ.erase i, J i j * σ j) + β * u * h i) := by
  rfl

/-- Discrete-time neuron update at matched step `δt = τ`. -/
def discreteNeuronStep {N : ℕ} (β u : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (h : Fin N → ℝ) (σ : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.tanh (β * (∑ j ∈ Finset.univ.erase i, J i j * σ j) + β * u * h i)

/-- Definitional unfolding of `discreteNeuronStep`. -/
theorem discreteNeuronStep_def {N : ℕ} (β u : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (h : Fin N → ℝ) (σ : Fin N → ℝ) (i : Fin N) :
    discreteNeuronStep β u J h σ i =
      Real.tanh (β * (∑ j ∈ Finset.univ.erase i, J i j * σ j) + β * u * h i) := by
  rfl

/-- Single discrete-time synaptic relaxation step `J ↦ (1 - ε) * J + ε * c`. -/
def discreteSynapseStep (ε c J : ℝ) : ℝ := (1 - ε) * J + ε * c

/-- Definitional unfolding of `discreteSynapseStep`. -/
@[simp] theorem discreteSynapseStep_def (ε c J : ℝ) :
    discreteSynapseStep ε c J = (1 - ε) * J + ε * c := by
  rfl

/-- Trajectory of the scalar discrete-time synaptic recurrence driven by forcing sequence
`cSeq : ℕ → ℝ` from initial state `J₀`. -/
def discreteSynapseSeq (ε : ℝ) (cSeq : ℕ → ℝ) (J₀ : ℝ) : ℕ → ℝ
  | 0 => J₀
  | n + 1 => discreteSynapseStep ε (cSeq n) (discreteSynapseSeq ε cSeq J₀ n)

/-- Initial value of `discreteSynapseSeq`. -/
@[simp, grind =] theorem discreteSynapseSeq_zero (ε : ℝ) (cSeq : ℕ → ℝ) (J₀ : ℝ) :
    discreteSynapseSeq ε cSeq J₀ 0 = J₀ := by
  rfl

/-- Recursive step of `discreteSynapseSeq`. -/
@[simp, grind =] theorem discreteSynapseSeq_succ (ε : ℝ) (cSeq : ℕ → ℝ) (J₀ : ℝ) (n : ℕ) :
    discreteSynapseSeq ε cSeq J₀ (n + 1) =
      (1 - ε) * discreteSynapseSeq ε cSeq J₀ n + ε * cSeq n := by
  rfl

end DynamicsDefs

section HebbianDefs

/-- Standard Hopfield / Hebbian coupling matrix `J_{ij} = (1 / K) ∑_{μ} ξ^μ_i ξ^μ_j`. -/
def hebbKernel {N K : ℕ} (ξ : Fin K → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (1 / (K : ℝ)) * ∑ μ : Fin K, ξ μ i * ξ μ j

/-- Entrywise evaluation of `hebbKernel`. -/
@[simp, grind =] theorem hebbKernel_apply {N K : ℕ} (ξ : Fin K → Fin N → ℝ) (i j : Fin N) :
    hebbKernel ξ i j = (1 / (K : ℝ)) * ∑ μ : Fin K, ξ μ i * ξ μ j := by
  rfl

/-- Generalized weighted Hebbian coupling matrix `J_{ij} = ∑_{μ} p_μ ξ^μ_i ξ^μ_j`. -/
def weightedHebbKernel {N K : ℕ} (p : Fin K → ℝ) (ξ : Fin K → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∑ μ : Fin K, p μ * ξ μ i * ξ μ j

/-- Entrywise evaluation of `weightedHebbKernel`. -/
@[simp, grind =] theorem weightedHebbKernel_apply {N K : ℕ} (p : Fin K → ℝ)
    (ξ : Fin K → Fin N → ℝ) (i j : Fin N) :
    weightedHebbKernel p ξ i j = ∑ μ : Fin K, p μ * ξ μ i * ξ μ j := by
  rfl

/-- Normalized Frobenius norm `‖A‖_F / N` of an `N × N` real matrix using Mathlib's Frobenius
norm instance `Matrix.frobeniusNormedAddCommGroup`. -/
def normalizedFrobeniusNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  let _ : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℝ) := Matrix.frobeniusNormedAddCommGroup
  ‖A‖ / (N : ℝ)

/-- Definitional unfolding of `normalizedFrobeniusNorm`. -/
theorem normalizedFrobeniusNorm_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    normalizedFrobeniusNorm A =
      (@Norm.norm (Matrix (Fin N) (Fin N) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toNorm A) / (N : ℝ) := by
  rfl

/-- Elementwise first-order standard-deviation fluctuation matrix `Δ_{ij}` in the stochastic
Pavlovian steady state. -/
def fluctuationMatrix {N K : ℕ} (β ε : ℝ) (p : Fin K → ℝ)
    (ξ : Fin K → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    Real.sqrt ((Real.tanh β ^ 2 / 2) * ε * (1 - (weightedHebbKernel p ξ i j) ^ 2))

/-- Entrywise evaluation of `fluctuationMatrix`. -/
@[simp, grind =] theorem fluctuationMatrix_apply {N K : ℕ} (β ε : ℝ) (p : Fin K → ℝ)
    (ξ : Fin K → Fin N → ℝ) (i j : Fin N) :
    fluctuationMatrix β ε p ξ i j =
      Real.sqrt ((Real.tanh β ^ 2 / 2) * ε * (1 - (weightedHebbKernel p ξ i j) ^ 2)) := by
  rfl

end HebbianDefs

section DreamingAndExperimentDefs

/-- Pattern correlation matrix `C_{μν} = (1 / N) ∑_i ξ^μ_i ξ^ν_i`. -/
def patternCorrelationMatrix {N K : ℕ} (ξ : Fin K → Fin N → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun μ ν ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ξ μ i * ξ ν i

/-- Entrywise evaluation of `patternCorrelationMatrix`. -/
@[simp, grind =] theorem patternCorrelationMatrix_apply {N K : ℕ} (ξ : Fin K → Fin N → ℝ)
    (μ ν : Fin K) :
    patternCorrelationMatrix ξ μ ν = (1 / (N : ℝ)) * ∑ i : Fin N, ξ μ i * ξ ν i := by
  rfl

/-- Kanter–Sompolinsky / dreaming coupling matrix
`J^{(Dream)}_{ij} = (1 / K) ∑_{μ,ν} ξ^μ_i (C⁻¹)_{μν} ξ^ν_j`. -/
def dreamingKernel {N K : ℕ} (ξ : Fin K → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (1 / (K : ℝ)) * ∑ μ : Fin K, ∑ ν : Fin K,
      ξ μ i * (patternCorrelationMatrix ξ)⁻¹ μ ν * ξ ν j

/-- Entrywise evaluation of `dreamingKernel`. -/
@[simp, grind =] theorem dreamingKernel_apply {N K : ℕ} (ξ : Fin K → Fin N → ℝ) (i j : Fin N) :
    dreamingKernel ξ i j =
      (1 / (K : ℝ)) * ∑ μ : Fin K, ∑ ν : Fin K,
        ξ μ i * (patternCorrelationMatrix ξ)⁻¹ μ ν * ξ ν j := by
  rfl

/-- Whitened / rotated dreaming patterns `ξ̃^μ_i = (C^{-1/2} ξ_i)_μ` constructed via `CFC.sqrt`
on `(patternCorrelationMatrix ξ)⁻¹`. -/
def rotatedPattern {N K : ℕ} (ξ : Fin K → Fin N → ℝ) (μ : Fin K) (i : Fin N) :
    ℝ :=
  ∑ ν : Fin K, CFC.sqrt (patternCorrelationMatrix ξ)⁻¹ μ ν * ξ ν i

/-- Definitional unfolding of `rotatedPattern`. -/
theorem rotatedPattern_def {N K : ℕ} (ξ : Fin K → Fin N → ℝ) (μ : Fin K) (i : Fin N) :
    rotatedPattern ξ μ i = ∑ ν : Fin K, CFC.sqrt (patternCorrelationMatrix ξ)⁻¹ μ ν * ξ ν i := by
  rfl

/-- Total local field `H_i = ∑_{j ≠ i} J_{ij} σ_j + u h̃_i` acting on neuron `i` in the
dreaming dynamics. -/
def dreamingTotalField {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ)
    (u : ℝ) (hTilde : Fin N → ℝ) (i : Fin N) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, J i j * σ j) + u * hTilde i

/-- Evaluation of `dreamingTotalField`. -/
@[simp, grind =] theorem dreamingTotalField_apply {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin N → ℝ) (u : ℝ) (hTilde : Fin N → ℝ) (i : Fin N) :
    dreamingTotalField J σ u hTilde i =
      (∑ j ∈ Finset.univ.erase i, J i j * σ j) + u * hTilde i := by
  rfl

/-- Repaired field normalization factor `V = ‖H‖_2 / √N` ensuring `‖H / V‖_2 = √N` whenever
`H ≠ 0` and `0 < N`. -/
def dreamingNormFactor {N : ℕ} (H : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, H i ^ 2) / Real.sqrt (N : ℝ)

/-- Definitional unfolding of `dreamingNormFactor`. -/
theorem dreamingNormFactor_def {N : ℕ} (H : Fin N → ℝ) :
    dreamingNormFactor H = Real.sqrt (∑ i : Fin N, H i ^ 2) / Real.sqrt (N : ℝ) := by
  rfl

/-- Literal reciprocal normalization factor `√N / ‖H‖_2` printed in the source text (used to
state the counterexample in `README.md#formalization-notes`). -/
def dreamingNormFactorLiteral {N : ℕ} (H : Fin N → ℝ) : ℝ :=
  Real.sqrt (N : ℝ) / Real.sqrt (∑ i : Fin N, H i ^ 2)

/-- Definitional unfolding of `dreamingNormFactorLiteral`. -/
theorem dreamingNormFactorLiteral_def {N : ℕ} (H : Fin N → ℝ) :
    dreamingNormFactorLiteral H = Real.sqrt (N : ℝ) / Real.sqrt (∑ i : Fin N, H i ^ 2) := by
  rfl

/-- Discrete dreaming synaptic update step using total field `H` and normalization factor `V`. -/
def dreamingSynapseStep {N : ℕ} (ε β : ℝ) (H : Fin N → ℝ) (V : ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (1 - ε) * J i j + ε * ((H i / V) * (H j / V) * Real.tanh β)

/-- Entrywise evaluation of `dreamingSynapseStep`. -/
@[simp, grind =] theorem dreamingSynapseStep_apply {N : ℕ} (ε β : ℝ) (H : Fin N → ℝ)
    (V : ℝ) (J : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    dreamingSynapseStep ε β H V J i j =
      (1 - ε) * J i j + ε * ((H i / V) * (H j / V) * Real.tanh β) := by
  rfl

/-- Mixed two-family Hebbian kernel `J^{(mixed)} = p J^{(1)} + (1 - p) J^{(2)}`. -/
def mixedHebbKernel {N K₁ K₂ : ℕ} (p : ℝ) (ξ₁ : Fin K₁ → Fin N → ℝ)
    (ξ₂ : Fin K₂ → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  p • hebbKernel ξ₁ + (1 - p) • hebbKernel ξ₂

/-- Entrywise evaluation of `mixedHebbKernel`. -/
@[simp, grind =] theorem mixedHebbKernel_apply {N K₁ K₂ : ℕ} (p : ℝ)
    (ξ₁ : Fin K₁ → Fin N → ℝ) (ξ₂ : Fin K₂ → Fin N → ℝ) (i j : Fin N) :
    mixedHebbKernel p ξ₁ ξ₂ i j =
      p * hebbKernel ξ₁ i j + (1 - p) * hebbKernel ξ₂ i j := by
  rfl

/-- Multi-family Hebbian kernel `∑_{a=1}^Ω p_a J^{(a)}` for `Ωf` concept families. -/
def familyMixedHebbKernel {N Ωf : ℕ} (Kfam : Fin Ωf → ℕ) (p : Fin Ωf → ℝ)
    (ξ : (a : Fin Ωf) → Fin (Kfam a) → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ a : Fin Ωf, p a • hebbKernel (ξ a)

/-- Entrywise evaluation of `familyMixedHebbKernel`. -/
@[simp, grind =] theorem familyMixedHebbKernel_apply {N Ωf : ℕ} (Kfam : Fin Ωf → ℕ)
    (p : Fin Ωf → ℝ) (ξ : (a : Fin Ωf) → Fin (Kfam a) → Fin N → ℝ) (i j : Fin N) :
    familyMixedHebbKernel Kfam p ξ i j = ∑ a : Fin Ωf, p a * hebbKernel (ξ a) i j := by
  change (∑ a : Fin Ωf, p a • hebbKernel (ξ a)) i j = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Mattis magnetization `m(σ¹, σ²) = (1 / N) ∑_i σ¹_i σ²_i` measuring overlap between two
neuron configurations. -/
def mattisMagnetization {N : ℕ} (σ₁ σ₂ : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, σ₁ i * σ₂ i) / (N : ℝ)

/-- Definitional unfolding of `mattisMagnetization`. -/
theorem mattisMagnetization_def {N : ℕ} (σ₁ σ₂ : Fin N → ℝ) :
    mattisMagnetization σ₁ σ₂ = (∑ i : Fin N, σ₁ i * σ₂ i) / (N : ℝ) := by
  rfl

/-- Scale-free power-law normalization constant `c_{K, γ} = (∑_{μ=1}^K μ^{-γ})⁻¹`. -/
def powerLawNormConst (K : ℕ) (γ : ℝ) : ℝ :=
  (∑ μ : Fin K, ((μ.1 : ℝ) + 1) ^ (-γ))⁻¹

/-- Definitional unfolding of `powerLawNormConst`. -/
theorem powerLawNormConst_def (K : ℕ) (γ : ℝ) :
    powerLawNormConst K γ = (∑ μ : Fin K, ((μ.1 : ℝ) + 1) ^ (-γ))⁻¹ := by
  rfl

/-- Scale-free pattern probability `p_μ = c_{K, γ} μ^{-γ}` for 1-based index `μ.1 + 1`. -/
def powerLawProb (K : ℕ) (γ : ℝ) (μ : Fin K) : ℝ :=
  powerLawNormConst K γ * ((μ.1 : ℝ) + 1) ^ (-γ)

/-- Definitional unfolding of `powerLawProb`. -/
theorem powerLawProb_def (K : ℕ) (γ : ℝ) (μ : Fin K) :
    powerLawProb K γ μ = powerLawNormConst K γ * ((μ.1 : ℝ) + 1) ^ (-γ) := by
  rfl

/-- Power-law weighted Hebbian kernel `J^{(power)}_{ij} = c_{K, γ} ∑_μ ξ^μ_i μ^{-γ} ξ^μ_j`. -/
def powerLawHebbKernel {N K : ℕ} (γ : ℝ) (ξ : Fin K → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  weightedHebbKernel (powerLawProb K γ) ξ

/-- Entrywise evaluation of `powerLawHebbKernel`. -/
@[simp, grind =] theorem powerLawHebbKernel_apply {N K : ℕ} (γ : ℝ)
    (ξ : Fin K → Fin N → ℝ) (i j : Fin N) :
    powerLawHebbKernel γ ξ i j = ∑ μ : Fin K, powerLawProb K γ μ * ξ μ i * ξ μ j := by
  rfl

end DreamingAndExperimentDefs

end

end

end Papers.arxiv_2405_03823
