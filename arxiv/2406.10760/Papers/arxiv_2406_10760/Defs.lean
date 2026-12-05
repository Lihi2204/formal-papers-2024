module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.Tightness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Foundational Definitions for Joint Parameter Estimations in Spin Glasses

Core mathematical definitions and basic API for joint estimation of the inverse temperature
$\beta > 0$ and external field $h \in \mathbb{R}$ in disordered spin-glass Ising models
(`arXiv:2406.10760`, Section 1):

- **Stochastic boundedness (`O_p` and `Ω_p`)**: `IsTightRatio` and `IsBoundedAwayInProb` for
  sequential families of probability spaces, guarding division by zero explicitly and bridging
  directly to `ProbabilityTheory.IsTightFamily`.
- **Graph-structured disordered couplings**: `disorderCouplingMatrix` ($J = d^{-1/2} A \odot G$),
  `SatisfiesSpinGlassGraphAssumptions` ($d \gg \log N$ and $d_{\max} \le C d$),
  `IsSubgaussianSymmMatrix`, and `IsThirdMomentSymmMatrix`.
- **Spin-glass Gibbs model**: `spinGlassPartition`, `spinGlassFreeEnergy`,
  `spinGlassGibbsMeasure`, and `spinGlassExpect`, wrapping `ProbabilityTheory.isingGibbsMeasure`
  at unit outer temperature with rescaled coupling $\beta \cdot J$ and uniform external field $h$.
- **Pseudolikelihood, scores, Hessian, and MPLE**: `localField`, `localFieldMean`,
  `spinGlassCondSingletonProb`, `pseudolikelihood`, `normalizedPseudolikelihood`, `scoreBeta`,
  `scoreField`, `sechSq`, `negHessian`, `detTildeTN`, `tildeTN`, `unweightedTN`, `IsMPLE`, and
  `mple`.

## Main declarations

- `Papers.arxiv_2406_10760.SatisfiesSpinGlassGraphAssumptions`
- `Papers.arxiv_2406_10760.IsTightRatio`, `Papers.arxiv_2406_10760.IsBoundedAwayInProb`
- `Papers.arxiv_2406_10760.disorderCouplingMatrix`,
  `Papers.arxiv_2406_10760.IsSubgaussianSymmMatrix`,
  `Papers.arxiv_2406_10760.IsThirdMomentSymmMatrix`
- `Papers.arxiv_2406_10760.spinGlassPartition`,
  `Papers.arxiv_2406_10760.spinGlassFreeEnergy`,
  `Papers.arxiv_2406_10760.spinGlassGibbsMeasure`, `Papers.arxiv_2406_10760.spinGlassExpect`
- `Papers.arxiv_2406_10760.localField`, `Papers.arxiv_2406_10760.localFieldMean`,
  `Papers.arxiv_2406_10760.spinGlassCondSingletonProb`,
  `Papers.arxiv_2406_10760.pseudolikelihood`,
  `Papers.arxiv_2406_10760.normalizedPseudolikelihood`,
  `Papers.arxiv_2406_10760.scoreBeta`, `Papers.arxiv_2406_10760.scoreField`,
  `Papers.arxiv_2406_10760.sechSq`, `Papers.arxiv_2406_10760.negHessian`,
  `Papers.arxiv_2406_10760.detTildeTN`, `Papers.arxiv_2406_10760.tildeTN`,
  `Papers.arxiv_2406_10760.unweightedTN`, `Papers.arxiv_2406_10760.IsMPLE`,
  `Papers.arxiv_2406_10760.mple`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`):
- Section 1.1 (`\label{eq:J-form}`, lines 90–104): `disorderCouplingMatrix`, `IsTightRatio`,
  `IsBoundedAwayInProb`.
- Section 1.2 (`\label{eq:model-def}`, lines
  107–189, `\bar{L}` at line 917, deterministic `\tilde{T}_N` at line 1009):
  `spinGlassPartition`, `spinGlassFreeEnergy`, `spinGlassGibbsMeasure`, `spinGlassExpect`,
  `localField`, `localFieldMean`, `spinGlassCondSingletonProb`, `pseudolikelihood`,
  `normalizedPseudolikelihood`, `scoreBeta`, `scoreField`, `sechSq`, `negHessian`, `detTildeTN`,
  `tildeTN`, `unweightedTN`, `IsMPLE`, `mple`.
- Section 1.3 (`\label{ass:graph}`, lines 247–280 and 375–377):
  `SatisfiesSpinGlassGraphAssumptions`, `IsSubgaussianSymmMatrix`, `IsThirdMomentSymmMatrix`.

## Formalization Notes

In `main.tex` line 122, the displayed expansion of
$\log \prod_{i=1}^N P_{\beta, h}(\sigma_i \mid \sigma_{j \ne i})$ writes a trailing $-\log 2$
instead of $-N \log 2$; Section 2.2 line 917 writes $\bar{L}(\beta, h \mid \sigma)$ correctly with
$-\log 2$ inside the average, which equals $L(\beta, h \mid \sigma) / N$ with $-N \log 2$ and
leaves all score and Hessian derivatives unchanged. We define `pseudolikelihood` with the exact
$-|V| \log 2$ constant term; see `README.md#formalization-notes`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_10760

/-! ### 1. Graph Degree Assumptions -/

/-- Graph degree assumptions on a family of finite simple graphs $\mathcal{G}_n$ on vertex types
$V_n$ (`ass:graph`): average degree grows super-logarithmically ($d_n / \log |V_n| \to \infty$)
and maximum degree is linearly bounded by average degree ($\Delta(\mathcal{G}_n) \le C d_n$
eventually along `l`). -/
def SatisfiesSpinGlassGraphAssumptions {ι : Type*} (l : Filter ι) {V : ι → Type*}
    [∀ n, Fintype (V n)] (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj]
    (C : ℝ) : Prop :=
  0 < C ∧
    Tendsto (fun n ↦ (Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ)) l atTop ∧
    ∀ᶠ n in l, ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree

/-- Definitional unfolding of `SatisfiesSpinGlassGraphAssumptions`. -/
theorem satisfiesSpinGlassGraphAssumptions_def {ι : Type*} (l : Filter ι) {V : ι → Type*}
    [∀ n, Fintype (V n)] (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj]
    (C : ℝ) :
    SatisfiesSpinGlassGraphAssumptions l Γ C =
      (0 < C ∧
        Tendsto (fun n ↦ (Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ)) l atTop ∧
        ∀ᶠ n in l, ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree) := by
  rfl

@[simp, grind =]
theorem satisfiesSpinGlassGraphAssumptions_iff {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ n, Fintype (V n)] {Γ : ∀ n, SimpleGraph (V n)} [∀ n, DecidableRel (Γ n).Adj]
    {C : ℝ} :
    SatisfiesSpinGlassGraphAssumptions l Γ C ↔
      0 < C ∧
        Tendsto (fun n ↦ (Γ n).averageDegree / Real.log (Fintype.card (V n) : ℝ)) l atTop ∧
        ∀ᶠ n in l, ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree := by
  exact Iff.rfl

/-! ### 2. Stochastic Boundedness Along Sequences of Probability Spaces (`O_p` and `Ω_p`) -/

section TightRatio

variable {ι : Type*} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Nonnegative stochastic big-O relation $U_n = O_p(V_n)$ along a filter `l` across a family of
measures `P n`: for every $\varepsilon > 0$, there exists $C \ge 0$ such that eventually along `l`,
$P_n(\{\omega \mid 0 \le U_n(\omega) \le C V_n(\omega)\}) \ge 1 - \varepsilon$. Writing the event in
multiplicative form guards against Mathlib's totalized $u / 0 = 0$ convention. -/
def IsTightRatio (P : ∀ n, Measure (Ω n)) (l : Filter ι)
    (U V : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n in l, 1 - ε ≤ (P n).real {ω | 0 ≤ U n ω ∧ U n ω ≤ C * V n ω}

/-- Definitional unfolding of `IsTightRatio`. -/
theorem isTightRatio_def (P : ∀ n, Measure (Ω n)) (l : Filter ι)
    (U V : ∀ n, Ω n → ℝ) :
    IsTightRatio P l U V =
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in l, 1 - ε ≤ (P n).real {ω | 0 ≤ U n ω ∧ U n ω ≤ C * V n ω} := by
  rfl

@[simp, grind =]
theorem isTightRatio_iff (P : ∀ n, Measure (Ω n)) (l : Filter ι)
    (U V : ∀ n, Ω n → ℝ) :
    IsTightRatio P l U V ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in l, 1 - ε ≤ (P n).real {ω | 0 ≤ U n ω ∧ U n ω ≤ C * V n ω} := by
  exact Iff.rfl

/-- Stochastic lower-boundedness $U_n = \Omega_p(V_n)$ along a filter `l` across a family of
measures `P n`: for every $\varepsilon > 0$, there exists $c > 0$ such that eventually along `l`,
$P_n(\{\omega \mid 0 \le V_n(\omega) \text{ and } c V_n(\omega) \le U_n(\omega)\}) \ge 1 -
\varepsilon$. -/
def IsBoundedAwayInProb (P : ∀ n, Measure (Ω n)) (l : Filter ι)
    (U V : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in l, 1 - ε ≤ (P n).real {ω | 0 ≤ V n ω ∧ c * V n ω ≤ U n ω}

/-- Definitional unfolding of `IsBoundedAwayInProb`. -/
theorem isBoundedAwayInProb_def (P : ∀ n, Measure (Ω n)) (l : Filter ι)
    (U V : ∀ n, Ω n → ℝ) :
    IsBoundedAwayInProb P l U V =
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n in l, 1 - ε ≤ (P n).real {ω | 0 ≤ V n ω ∧ c * V n ω ≤ U n ω} := by
  rfl

@[simp, grind =]
theorem isBoundedAwayInProb_iff (P : ∀ n, Measure (Ω n)) (l : Filter ι)
    (U V : ∀ n, Ω n → ℝ) :
    IsBoundedAwayInProb P l U V ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n in l, 1 - ε ≤ (P n).real {ω | 0 ≤ V n ω ∧ c * V n ω ≤ U n ω} := by
  exact Iff.rfl

/-- Complement-tail criterion for `IsTightRatio` on probability spaces when $U_n \ge 0$. -/
theorem isTightRatio_of_tail_le {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {l : Filter ι} {U V : ∀ n, Ω n → ℝ}
    (hU_nonneg : ∀ᶠ n in l, ∀ ω, 0 ≤ U n ω)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in l,
        NullMeasurableSet {ω | U n ω ≤ C * V n ω} (P n) ∧
        (P n).real {ω | C * V n ω < U n ω} ≤ ε) :
    IsTightRatio P l U V := by
  intro ε hε
  obtain ⟨C, hC, hEv⟩ := htail ε hε
  refine ⟨C, hC, (hU_nonneg.and hEv).mono fun n ⟨hUn, hm, htn⟩ ↦ ?_⟩
  have hset : {ω | 0 ≤ U n ω ∧ U n ω ≤ C * V n ω} = {ω | U n ω ≤ C * V n ω} := by
    ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hUn ω, h⟩⟩
  have hcompl : ({ω | U n ω ≤ C * V n ω})ᶜ = {ω | C * V n ω < U n ω} := by
    ext ω; simp [not_le]
  rw [hset]
  have hprob := probReal_compl_eq_one_sub₀ (μ := P n) hm
  rw [hcompl] at hprob
  linarith

/-- Complement-tail criterion for `IsBoundedAwayInProb` on probability spaces when $V_n \ge 0$. -/
theorem isBoundedAwayInProb_of_tail_le {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {l : Filter ι} {U V : ∀ n, Ω n → ℝ}
    (hV_nonneg : ∀ᶠ n in l, ∀ ω, 0 ≤ V n ω)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in l,
        NullMeasurableSet {ω | c * V n ω ≤ U n ω} (P n) ∧
        (P n).real {ω | U n ω < c * V n ω} ≤ ε) :
    IsBoundedAwayInProb P l U V := by
  intro ε hε
  obtain ⟨c, hc, hEv⟩ := htail ε hε
  refine ⟨c, hc, (hV_nonneg.and hEv).mono fun n ⟨hVn, hm, htn⟩ ↦ ?_⟩
  have hset : {ω | 0 ≤ V n ω ∧ c * V n ω ≤ U n ω} = {ω | c * V n ω ≤ U n ω} := by
    ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hVn ω, h⟩⟩
  have hcompl : ({ω | c * V n ω ≤ U n ω})ᶜ = {ω | U n ω < c * V n ω} := by
    ext ω; simp [not_le]
  rw [hset]
  have hprob := probReal_compl_eq_one_sub₀ (μ := P n) hm
  rw [hcompl] at hprob
  linarith

/-- On a fixed probability space `(Ω₀, μ)`, `IsTightRatio` with positive deterministic rates
$v_n > 0$ and measurable nonnegative $U_n$ coincides with `ProbabilityTheory.IsTightFamily` of the
rescaled family $U_n / v_n$. -/
theorem isTightRatio_const_space_iff_isTightFamily {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] {l : Filter ι}
    {U : ι → Ω₀ → ℝ} {v : ι → ℝ}
    (hU_nonneg : ∀ n ω, 0 ≤ U n ω) (hU_meas : ∀ n, AEMeasurable (U n) μ)
    (hv_pos : ∀ n, 0 < v n) :
    IsTightRatio (fun _ ↦ μ) l U (fun n _ ↦ v n) ↔
      IsTightFamily μ l (fun n ω ↦ U n ω / v n) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hEv⟩ := h ε hε
    refine ⟨C, hC, hEv.mono fun n hn ↦ ?_⟩
    have hm : NullMeasurableSet {ω | 0 ≤ U n ω ∧ U n ω ≤ C * v n} μ := by
      have hset : {ω | 0 ≤ U n ω ∧ U n ω ≤ C * v n} = {ω | U n ω ≤ C * v n} := by
        ext ω; exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨hU_nonneg n ω, hh⟩⟩
      rw [hset]
      exact (hU_meas n).nullMeasurable measurableSet_Iic
    have hcompl : ({ω | 0 ≤ U n ω ∧ U n ω ≤ C * v n})ᶜ = {ω | C < ‖U n ω / v n‖} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hU_nonneg n ω, true_and, not_le,
        Real.norm_of_nonneg (div_nonneg (hU_nonneg n ω) (hv_pos n).le), lt_div_iff₀ (hv_pos n)]
    have hprob := probReal_compl_eq_one_sub₀ (μ := μ) hm
    rw [hcompl] at hprob
    have hle_real : μ.real {ω | C < ‖U n ω / v n‖} ≤ ε := by linarith
    rw [measureReal_def] at hle_real
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hε.le).mpr hle_real
  · intro h ε hε
    obtain ⟨C, hC, hEv⟩ := h ε hε
    refine ⟨C, hC, hEv.mono fun n hn ↦ ?_⟩
    have hset : {ω | 0 ≤ U n ω ∧ U n ω ≤ C * v n} = {ω | U n ω ≤ C * v n} := by
      ext ω; exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨hU_nonneg n ω, hh⟩⟩
    have hm : NullMeasurableSet {ω | U n ω ≤ C * v n} μ :=
      (hU_meas n).nullMeasurable measurableSet_Iic
    have hcompl : ({ω | U n ω ≤ C * v n})ᶜ = {ω | C < ‖U n ω / v n‖} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
        Real.norm_of_nonneg (div_nonneg (hU_nonneg n ω) (hv_pos n).le), lt_div_iff₀ (hv_pos n)]
    rw [hset]
    have hprob := probReal_compl_eq_one_sub₀ (μ := μ) hm
    rw [hcompl] at hprob
    have hle_real : μ.real {ω | C < ‖U n ω / v n‖} ≤ ε := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hε.le hn
    linarith

end TightRatio

/-! ### 3. Disordered Coupling Matrix and Random Disorder Conditions -/

section DisorderMatrix

/-- Graph-modulated disorder coupling matrix $J = d^{-1/2} (A_{\mathcal{G}} \odot G)$
(`eq:J-form`), where $d$ is the average degree of $\mathcal{G}$ and $A_{\mathcal{G}}$ is its real
adjacency matrix. When $d = 0$ (an edgeless or empty graph), $A_{\mathcal{G}} = 0$ and $J = 0$. -/
noncomputable def disorderCouplingMatrix {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / Real.sqrt Γ.averageDegree) • Matrix.hadamard (Γ.adjMatrix ℝ) G

/-- Definitional unfolding of `disorderCouplingMatrix`. -/
theorem disorderCouplingMatrix_def {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : Matrix V V ℝ) :
    disorderCouplingMatrix Γ G =
      (1 / Real.sqrt Γ.averageDegree) • Matrix.hadamard (Γ.adjMatrix ℝ) G := by
  rfl

@[simp, grind =]
theorem disorderCouplingMatrix_apply {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : Matrix V V ℝ) (i j : V) :
    disorderCouplingMatrix Γ G i j =
      (1 / Real.sqrt Γ.averageDegree) * (if Γ.Adj i j then G i j else 0) := by
  simp [disorderCouplingMatrix, Matrix.hadamard, SimpleGraph.adjMatrix_apply]

/-- Diagonal entries of `disorderCouplingMatrix Γ G` vanish identically since simple graphs are
loopless. -/
theorem disorderCouplingMatrix_diag {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : Matrix V V ℝ) (i : V) :
    disorderCouplingMatrix Γ G i i = 0 := by
  simp [SimpleGraph.irrefl]

/-- If the disorder matrix $G$ is symmetric, then `disorderCouplingMatrix Γ G` is symmetric. -/
theorem isSymm_disorderCouplingMatrix {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Matrix V V ℝ} (hG : G.IsSymm) :
    (disorderCouplingMatrix Γ G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, disorderCouplingMatrix_apply, hG.apply j i]
  by_cases hadj : Γ.Adj j i
  · simp [hadj, hadj.symm]
  · have hadj' : ¬ Γ.Adj i j := fun h ↦ hadj h.symm
    simp [hadj, hadj']

/-- A random matrix $G : \Omega \to \mathrm{Matrix}\,V\,V\,\mathbb{R}$ on a linearly ordered vertex
type $V$ is a *symmetric $\kappa^2$-sub-Gaussian random matrix with vanishing diagonal* under $\mu$
(Section 1.3, line 279) if every realization is symmetric with zero diagonal, every entry is
measurable, its strictly upper-triangular entries $\{G_{i, j} \mid i < j\}$ are mutually
independent under $\mu$, and each such entry satisfies `HasSubgaussianMGF` with variance proxy
$\kappa^2$ (hence $\mathbb{E}[G_{i, j}] = 0$ and
$\mathbb{E}[e^{s G_{i, j}}] \le e^{\kappa^2 s^2 / 2}$). -/
def IsSubgaussianSymmMatrix {Ω V : Type*} [MeasurableSpace Ω] [LinearOrder V]
    (μ : Measure Ω) (G : Ω → Matrix V V ℝ) (κ : ℝ≥0) : Prop :=
  (∀ ω, (G ω).IsSymm) ∧
    (∀ ω i, G ω i i = 0) ∧
    (∀ i j, Measurable (fun ω ↦ G ω i j)) ∧
    iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) μ ∧
    ∀ p : {p : V × V // p.1 < p.2}, HasSubgaussianMGF (fun ω ↦ G ω p.1.1 p.1.2) (κ ^ 2) μ

/-- Definitional unfolding of `IsSubgaussianSymmMatrix`. -/
theorem isSubgaussianSymmMatrix_def {Ω V : Type*} [MeasurableSpace Ω] [LinearOrder V]
    (μ : Measure Ω) (G : Ω → Matrix V V ℝ) (κ : ℝ≥0) :
    IsSubgaussianSymmMatrix μ G κ =
      ((∀ ω, (G ω).IsSymm) ∧
        (∀ ω i, G ω i i = 0) ∧
        (∀ i j, Measurable (fun ω ↦ G ω i j)) ∧
        iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) μ ∧
        ∀ p : {p : V × V // p.1 < p.2},
          HasSubgaussianMGF (fun ω ↦ G ω p.1.1 p.1.2) (κ ^ 2) μ) := by
  rfl

@[simp, grind =]
theorem isSubgaussianSymmMatrix_iff {Ω V : Type*} [MeasurableSpace Ω] [LinearOrder V]
    {μ : Measure Ω} {G : Ω → Matrix V V ℝ} {κ : ℝ≥0} :
    IsSubgaussianSymmMatrix μ G κ ↔
      (∀ ω, (G ω).IsSymm) ∧
        (∀ ω i, G ω i i = 0) ∧
        (∀ i j, Measurable (fun ω ↦ G ω i j)) ∧
        iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) μ ∧
        ∀ p : {p : V × V // p.1 < p.2},
          HasSubgaussianMGF (fun ω ↦ G ω p.1.1 p.1.2) (κ ^ 2) μ := by
  exact Iff.rfl

/-- A symmetric random matrix $G : \Omega \to \mathrm{Matrix}\,V\,V\,\mathbb{R}$ with vanishing
diagonal satisfying the third-moment disorder condition (`eq:disorder-cond`): its strictly
upper-triangular entries $\{G_{i, j} \mid i < j\}$ are mutually independent with
$\mathbb{E}[G_{i, j}] = 0$, $\mathbb{E}[G_{i, j}^2] = 1$, and
$\mathbb{E}[|G_{i, j}|^3] \le B$. -/
def IsThirdMomentSymmMatrix {Ω V : Type*} [MeasurableSpace Ω] [LinearOrder V]
    (μ : Measure Ω) (G : Ω → Matrix V V ℝ) (B : ℝ) : Prop :=
  0 < B ∧
    (∀ ω, (G ω).IsSymm) ∧
    (∀ ω i, G ω i i = 0) ∧
    (∀ i j, Measurable (fun ω ↦ G ω i j)) ∧
    iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) μ ∧
    ∀ p : {p : V × V // p.1 < p.2},
      Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) μ ∧
      ∫ ω, G ω p.1.1 p.1.2 ∂μ = 0 ∧
      ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂μ = 1 ∧
      ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂μ ≤ B

/-- Definitional unfolding of `IsThirdMomentSymmMatrix`. -/
theorem isThirdMomentSymmMatrix_def {Ω V : Type*} [MeasurableSpace Ω] [LinearOrder V]
    (μ : Measure Ω) (G : Ω → Matrix V V ℝ) (B : ℝ) :
    IsThirdMomentSymmMatrix μ G B =
      (0 < B ∧
        (∀ ω, (G ω).IsSymm) ∧
        (∀ ω i, G ω i i = 0) ∧
        (∀ i j, Measurable (fun ω ↦ G ω i j)) ∧
        iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) μ ∧
        ∀ p : {p : V × V // p.1 < p.2},
          Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) μ ∧
          ∫ ω, G ω p.1.1 p.1.2 ∂μ = 0 ∧
          ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂μ = 1 ∧
          ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂μ ≤ B) := by
  rfl

@[simp, grind =]
theorem isThirdMomentSymmMatrix_iff {Ω V : Type*} [MeasurableSpace Ω] [LinearOrder V]
    {μ : Measure Ω} {G : Ω → Matrix V V ℝ} {B : ℝ} :
    IsThirdMomentSymmMatrix μ G B ↔
      0 < B ∧
        (∀ ω, (G ω).IsSymm) ∧
        (∀ ω i, G ω i i = 0) ∧
        (∀ i j, Measurable (fun ω ↦ G ω i j)) ∧
        iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) μ ∧
        ∀ p : {p : V × V // p.1 < p.2},
          Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) μ ∧
          ∫ ω, G ω p.1.1 p.1.2 ∂μ = 0 ∧
          ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂μ = 1 ∧
          ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂μ ≤ B := by
  exact Iff.rfl

end DisorderMatrix

/-! ### 4. Spin-Glass Gibbs Measure, Partition Function, and Free Energy -/

section SpinGlassGibbs

variable {V : Type*} [Fintype V]

/-- Partition function $Z_V(\beta, h) = \sum_{\sigma \in \{-1, +1\}^V}
\exp(\frac{\beta}{2} \langle J \sigma, \sigma \rangle + h \langle \sigma, \mathbf{1} \rangle)$
of the spin-glass Ising model (`eq:model-def`), realized via `ProbabilityTheory.isingPartition`
at unit outer temperature with rescaled coupling $\beta \cdot J$ and uniform external field $h$. -/
noncomputable def spinGlassPartition (J : Matrix V V ℝ) (β h : ℝ) : ℝ :=
  isingPartition 1 (β • J) (fun _ ↦ h)

/-- Definitional unfolding of `spinGlassPartition`. -/
theorem spinGlassPartition_def (J : Matrix V V ℝ) (β h : ℝ) :
    spinGlassPartition J β h = isingPartition 1 (β • J) (fun _ ↦ h) := by
  rfl

/-- Strict positivity of the spin-glass partition function $Z_V(\beta, h) > 0$. -/
theorem spinGlassPartition_pos (J : Matrix V V ℝ) (β h : ℝ) :
    0 < spinGlassPartition J β h := by
  rw [spinGlassPartition_def]
  exact isingPartition_pos 1 (β • J) (fun _ ↦ h)

/-- Normalized finite-volume free energy $F_V(\beta, h) = |V|^{-1} \log Z_V(\beta, h)$
(Section 1.2, line 116). -/
noncomputable def spinGlassFreeEnergy (J : Matrix V V ℝ) (β h : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * Real.log (spinGlassPartition J β h)

/-- Definitional unfolding of `spinGlassFreeEnergy`. -/
theorem spinGlassFreeEnergy_def (J : Matrix V V ℝ) (β h : ℝ) :
    spinGlassFreeEnergy J β h =
      (1 / (Fintype.card V : ℝ)) * Real.log (spinGlassPartition J β h) := by
  rfl

/-- Spin-glass Boltzmann–Gibbs probability measure $P_{\beta, h}$ on Boolean spin configurations
`V → Bool` (`eq:model-def`), wrapping `ProbabilityTheory.isingGibbsMeasure 1 (β • J) (fun _ ↦ h)`.
Using outer temperature $1$ ensures the field term is $h \sum_i s(\sigma_i)$ rather than
$\beta h \sum_i s(\sigma_i)$, matching `eq:model-def` for all $(\beta, h) \in \mathbb{R}^2$. -/
noncomputable def spinGlassGibbsMeasure (J : Matrix V V ℝ) (β h : ℝ) : Measure (V → Bool) :=
  isingGibbsMeasure 1 (β • J) (fun _ ↦ h)

/-- Definitional unfolding of `spinGlassGibbsMeasure`. -/
theorem spinGlassGibbsMeasure_def (J : Matrix V V ℝ) (β h : ℝ) :
    spinGlassGibbsMeasure J β h = isingGibbsMeasure 1 (β • J) (fun _ ↦ h) := by
  rfl

/-- `spinGlassGibbsMeasure J β h` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureSpinGlassGibbsMeasure (J : Matrix V V ℝ) (β h : ℝ) :
    IsProbabilityMeasure (spinGlassGibbsMeasure J β h) := by
  rw [spinGlassGibbsMeasure_def]; infer_instance

/-- Gibbs expectation $\langle f(\tau) \rangle_{\beta, h} = \int f\,d P_{\beta, h}$ of an
observable $f : (V \to \mathrm{Bool}) \to \mathbb{R}$. -/
noncomputable def spinGlassExpect (J : Matrix V V ℝ) (β h : ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  isingExpect 1 (β • J) (fun _ ↦ h) f

/-- Definitional unfolding of `spinGlassExpect`. -/
theorem spinGlassExpect_def (J : Matrix V V ℝ) (β h : ℝ) (f : (V → Bool) → ℝ) :
    spinGlassExpect J β h f = isingExpect 1 (β • J) (fun _ ↦ h) f := by
  rfl

/-- Integral representation $\langle f(\tau) \rangle_{\beta, h} = \int f\,d P_{\beta, h}$. -/
theorem spinGlassExpect_eq_integral (J : Matrix V V ℝ) (β h : ℝ) (f : (V → Bool) → ℝ) :
    spinGlassExpect J β h f = ∫ σ, f σ ∂spinGlassGibbsMeasure J β h := by
  rw [spinGlassExpect_def, spinGlassGibbsMeasure_def, isingExpect_def]

/-- Finite-sum representation of `spinGlassExpect` over singleton probabilities. -/
theorem spinGlassExpect_eq_sum [DecidableEq V] (J : Matrix V V ℝ) (β h : ℝ)
    (f : (V → Bool) → ℝ) :
    spinGlassExpect J β h f =
      ∑ σ : V → Bool, (spinGlassGibbsMeasure J β h).real {σ} * f σ := by
  rw [spinGlassExpect_def, isingExpect_eq_sum, Finset.sum_div]
  refine Finset.sum_congr (by ext σ; simp) fun σ _ ↦ ?_
  rw [spinGlassGibbsMeasure_def, isingGibbsMeasure_real_singleton, div_mul_eq_mul_div]

/-- Unnormalized Boltzmann weight identity matching `eq:model-def`:
$w_{1, \beta J, h}(\sigma) = \exp(\frac{\beta}{2} \sum_{i, j} J_{i, j} s(\sigma_i) s(\sigma_j) +
h \sum_i s(\sigma_i))$. -/
theorem isingBoltzmannWeight_spinGlass_eq (J : Matrix V V ℝ) (β h : ℝ) (σ : V → Bool) :
    isingBoltzmannWeight 1 (β • J) (fun _ ↦ h) σ =
      Real.exp ((β / 2) * (∑ i : V, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) +
        h * ∑ i : V, isingSpin (σ i)) := by
  rw [isingBoltzmannWeight_def, isingHamiltonian_def]
  congr 1
  have h1 : (∑ i : V, ∑ j : V, (β • J) i j * isingSpin (σ i) * isingSpin (σ j)) =
      β * ∑ i : V, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have h2 : (∑ i : V, h * isingSpin (σ i)) = h * ∑ i : V, isingSpin (σ i) :=
    (Finset.mul_sum _ _ _).symm
  rw [h1, h2]
  ring

/-- Real singleton probability under $P_{\beta, h}$ (`eq:model-def`). -/
@[simp, grind =]
theorem spinGlassGibbsMeasure_real_singleton (J : Matrix V V ℝ) (β h : ℝ) (σ : V → Bool) :
    (spinGlassGibbsMeasure J β h).real {σ} =
      Real.exp ((β / 2) * (∑ i : V, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) +
        h * ∑ i : V, isingSpin (σ i)) / spinGlassPartition J β h := by
  rw [spinGlassGibbsMeasure_def, spinGlassPartition_def, isingGibbsMeasure_real_singleton,
    isingBoltzmannWeight_spinGlass_eq]

end SpinGlassGibbs

/-! ### 5. Local Fields, Pseudolikelihood, Scores, Hessian, and MPLE -/

section PseudolikelihoodDefs

variable {V : Type*} [Fintype V]

/-- Local interaction field $m_i(\sigma) = \sum_{j \in V} J_{i, j} s(\sigma_j)$ at site $i \in V$
(Section 1.2, line 130). -/
def localField (J : Matrix V V ℝ) (σ : V → Bool) (i : V) : ℝ :=
  ∑ j : V, J i j * isingSpin (σ j)

/-- Definitional unfolding of `localField`. -/
theorem localField_def (J : Matrix V V ℝ) (σ : V → Bool) (i : V) :
    localField J σ i = ∑ j : V, J i j * isingSpin (σ j) := by
  rfl

@[simp, grind =]
theorem localField_apply (J : Matrix V V ℝ) (σ : V → Bool) (i : V) :
    localField J σ i = ∑ j : V, J i j * isingSpin (σ j) := by
  rfl

/-- When $J_{i, i} = 0$, the local field $m_i(\sigma)$ depends only on coordinates $j \ne i$, so
updating $\sigma$ at $i$ leaves $m_i(\sigma)$ invariant. -/
theorem localField_update_self [DecidableEq V] {J : Matrix V V ℝ} (hJdiag : ∀ k, J k k = 0)
    (σ : V → Bool) (i : V) (b : Bool) :
    localField J (Function.update σ i b) i = localField J σ i := by
  simp only [localField_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp [hJdiag j]
  · simp [Function.update_of_ne hji]

/-- Empirical mean $\bar{m}(\sigma) = |V|^{-1} \sum_{i \in V} m_i(\sigma)$ of the local fields
(Section 1.2, line 154). -/
noncomputable def localFieldMean (J : Matrix V V ℝ) (σ : V → Bool) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ i : V, localField J σ i

/-- Definitional unfolding of `localFieldMean`. -/
theorem localFieldMean_def (J : Matrix V V ℝ) (σ : V → Bool) :
    localFieldMean J σ = (1 / (Fintype.card V : ℝ)) * ∑ i : V, localField J σ i := by
  rfl

/-- Single-site conditional Gibbs probability $P_{\beta, h}(\tau_i = \sigma_i \mid \tau_{j \ne i} =
\sigma_{j \ne i})$, expressed as the ratio of singleton masses over the two single-spin states at
coordinate $i$. -/
noncomputable def spinGlassCondSingletonProb [DecidableEq V] (J : Matrix V V ℝ) (β h : ℝ)
    (σ : V → Bool) (i : V) : ℝ :=
  (spinGlassGibbsMeasure J β h).real {σ} /
    ((spinGlassGibbsMeasure J β h).real {Function.update σ i true} +
      (spinGlassGibbsMeasure J β h).real {Function.update σ i false})

/-- Definitional unfolding of `spinGlassCondSingletonProb`. -/
theorem spinGlassCondSingletonProb_def [DecidableEq V] (J : Matrix V V ℝ) (β h : ℝ)
    (σ : V → Bool) (i : V) :
    spinGlassCondSingletonProb J β h σ i =
      (spinGlassGibbsMeasure J β h).real {σ} /
        ((spinGlassGibbsMeasure J β h).real {Function.update σ i true} +
          (spinGlassGibbsMeasure J β h).real {Function.update σ i false}) := by
  rfl

/-- Unnormalized log-pseudolikelihood function
$L(\beta, h \mid \sigma) = \sum_{i \in V} \bigl(s(\sigma_i)(\beta m_i(\sigma) + h) -
\log \cosh(\beta m_i(\sigma) + h) - \log 2\bigr)$ (`eq:likeli` with exact $-|V|\log 2$ constant). -/
noncomputable def pseudolikelihood (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) : ℝ :=
  ∑ i : V,
    (isingSpin (σ i) * (β * localField J σ i + h) -
      Real.log (Real.cosh (β * localField J σ i + h)) - Real.log 2)

/-- Definitional unfolding of `pseudolikelihood`. -/
theorem pseudolikelihood_def (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    pseudolikelihood J σ β h =
      ∑ i : V,
        (isingSpin (σ i) * (β * localField J σ i + h) -
          Real.log (Real.cosh (β * localField J σ i + h)) - Real.log 2) := by
  rfl

/-- Normalized log-pseudolikelihood $\bar{L}(\beta, h \mid \sigma) = |V|^{-1} L(\beta, h \mid
\sigma)$ (Section 2.2, line 917). -/
noncomputable def normalizedPseudolikelihood (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * pseudolikelihood J σ β h

/-- Definitional unfolding of `normalizedPseudolikelihood`. -/
theorem normalizedPseudolikelihood_def (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    normalizedPseudolikelihood J σ β h =
      (1 / (Fintype.card V : ℝ)) * pseudolikelihood J σ β h := by
  rfl

/-- Expanded sum expression for `normalizedPseudolikelihood` matching Section 2.2 line 917. -/
theorem normalizedPseudolikelihood_eq_sum (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    normalizedPseudolikelihood J σ β h =
      (1 / (Fintype.card V : ℝ)) * ∑ i : V,
        (isingSpin (σ i) * (β * localField J σ i + h) -
          Real.log (Real.cosh (β * localField J σ i + h)) - Real.log 2) := by
  rfl

/-- Inverse-temperature score function
$S(\beta, h \mid \sigma) = \frac{\partial L}{\partial \beta} =
\sum_{i \in V} m_i(\sigma)(s(\sigma_i) - \tanh(\beta m_i(\sigma) + h))$ (`eq:score`). -/
noncomputable def scoreBeta (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) : ℝ :=
  ∑ i : V, localField J σ i * (isingSpin (σ i) - Real.tanh (β * localField J σ i + h))

/-- Definitional unfolding of `scoreBeta`. -/
theorem scoreBeta_def (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    scoreBeta J σ β h =
      ∑ i : V, localField J σ i * (isingSpin (σ i) - Real.tanh (β * localField J σ i + h)) := by
  rfl

/-- External-field score function
$Q(\beta, h \mid \sigma) = \frac{\partial L}{\partial h} =
\sum_{i \in V} (s(\sigma_i) - \tanh(\beta m_i(\sigma) + h))$ (`eq:score2`). -/
noncomputable def scoreField (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) : ℝ :=
  ∑ i : V, (isingSpin (σ i) - Real.tanh (β * localField J σ i + h))

/-- Definitional unfolding of `scoreField`. -/
theorem scoreField_def (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    scoreField J σ β h =
      ∑ i : V, (isingSpin (σ i) - Real.tanh (β * localField J σ i + h)) := by
  rfl

/-- Hyperbolic-secant-squared weight $\theta_i(\beta, h \mid \sigma) =
\mathrm{sech}^2(\beta m_i(\sigma) + h) = (\cosh(\beta m_i(\sigma) + h))^{-2}$
(Section 1.2, line 140). -/
noncomputable def sechSq (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) (i : V) : ℝ :=
  (Real.cosh (β * localField J σ i + h))⁻¹ ^ 2

/-- Definitional unfolding of `sechSq`. -/
theorem sechSq_def (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) (i : V) :
    sechSq J σ β h i = (Real.cosh (β * localField J σ i + h))⁻¹ ^ 2 := by
  rfl

@[simp, grind =]
theorem sechSq_apply (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) (i : V) :
    sechSq J σ β h i = (Real.cosh (β * localField J σ i + h))⁻¹ ^ 2 := by
  rfl

/-- Strict positivity of $\theta_i(\beta, h \mid \sigma) = \mathrm{sech}^2(\beta m_i(\sigma) + h)$.
-/
theorem sechSq_pos (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) (i : V) :
    0 < sechSq J σ β h i := by
  rw [sechSq_apply]
  exact pow_pos (inv_pos.mpr (Real.cosh_pos _)) 2

/-- Upper bound $\theta_i(\beta, h \mid \sigma) \le 1$ since $\cosh(x) \ge 1$. -/
theorem sechSq_le_one (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) (i : V) :
    sechSq J σ β h i ≤ 1 := by
  rw [sechSq_apply]
  have hinv : (Real.cosh (β * localField J σ i + h))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have hnonneg : 0 ≤ (Real.cosh (β * localField J σ i + h))⁻¹ :=
    inv_nonneg.mpr (Real.cosh_pos _).le
  nlinarith

/-- Identity $\theta_i(\beta, h \mid \sigma) = 1 - \tanh^2(\beta m_i(\sigma) + h)$. -/
theorem sechSq_eq_one_sub_tanh_sq (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) (i : V) :
    sechSq J σ β h i = 1 - Real.tanh (β * localField J σ i + h) ^ 2 := by
  rw [sechSq_apply]
  set u := β * localField J σ i + h
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq u
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow]
  field_simp [hc]
  linarith

/-- Negative $2 \times 2$ Hessian matrix $H(\beta, h \mid \sigma)$ of $L(\beta, h \mid \sigma)$
(`eq:hess`, lines 133–136). -/
noncomputable def negHessian (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => ∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i
    | 0, 1 => ∑ i : V, localField J σ i * sechSq J σ β h i
    | 1, 0 => ∑ i : V, localField J σ i * sechSq J σ β h i
    | 1, 1 => ∑ i : V, sechSq J σ β h i

/-- Definitional unfolding of `negHessian`. -/
theorem negHessian_def (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    negHessian J σ β h =
      Matrix.of fun r c ↦
        match r, c with
        | 0, 0 => ∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i
        | 0, 1 => ∑ i : V, localField J σ i * sechSq J σ β h i
        | 1, 0 => ∑ i : V, localField J σ i * sechSq J σ β h i
        | 1, 1 => ∑ i : V, sechSq J σ β h i := by
  rfl

@[simp, grind =]
theorem negHessian_zero_zero (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    negHessian J σ β h 0 0 = ∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i := by rfl

@[simp, grind =]
theorem negHessian_zero_one (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    negHessian J σ β h 0 1 = ∑ i : V, localField J σ i * sechSq J σ β h i := by rfl

@[simp, grind =]
theorem negHessian_one_zero (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    negHessian J σ β h 1 0 = ∑ i : V, localField J σ i * sechSq J σ β h i := by rfl

@[simp, grind =]
theorem negHessian_one_one (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    negHessian J σ β h 1 1 = ∑ i : V, sechSq J σ β h i := by rfl

/-- `negHessian J σ β h` is symmetric. -/
theorem isSymm_negHessian (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    (negHessian J σ β h).IsSymm := by
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

/-- Deterministic weighted empirical dispersion functional
$\tilde{T}_V(\beta, h; m) = |V|^{-2} \sum_{i, j \in V} \mathrm{sech}^2(\beta m_i + h)
\mathrm{sech}^2(\beta m_j + h) (m_i - m_j)^2$ on an arbitrary real sequence $m : V \to \mathbb{R}$
(Section 2.2, line 1009). -/
noncomputable def detTildeTN (β h : ℝ) (m : V → ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ) ^ 2) *
    ∑ i : V, ∑ j : V,
      (Real.cosh (β * m i + h))⁻¹ ^ 2 * (Real.cosh (β * m j + h))⁻¹ ^ 2 * (m i - m j) ^ 2

/-- Definitional unfolding of `detTildeTN`. -/
theorem detTildeTN_def (β h : ℝ) (m : V → ℝ) :
    detTildeTN β h m =
      (1 / (Fintype.card V : ℝ) ^ 2) *
        ∑ i : V, ∑ j : V,
          (Real.cosh (β * m i + h))⁻¹ ^ 2 * (Real.cosh (β * m j + h))⁻¹ ^ 2 * (m i - m j) ^ 2 := by
  rfl

/-- Nonnegativity of `detTildeTN`. -/
theorem detTildeTN_nonneg (β h : ℝ) (m : V → ℝ) : 0 ≤ detTildeTN β h m := by
  rw [detTildeTN_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

/-- Weighted empirical variance functional
$\widetilde{T}_V(\beta, h \mid \sigma) = |V|^{-2} \sum_{i, j \in V} \theta_i \theta_j
(m_i(\sigma) - m_j(\sigma))^2$ (`eq:det-hess`). -/
noncomputable def tildeTN (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ) ^ 2) *
    ∑ i : V, ∑ j : V, sechSq J σ β h i * sechSq J σ β h j *
      (localField J σ i - localField J σ j) ^ 2

/-- Definitional unfolding of `tildeTN`. -/
theorem tildeTN_def (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    tildeTN J σ β h =
      (1 / (Fintype.card V : ℝ) ^ 2) *
        ∑ i : V, ∑ j : V, sechSq J σ β h i * sechSq J σ β h j *
          (localField J σ i - localField J σ j) ^ 2 := by
  rfl

/-- `tildeTN J σ β h` is the deterministic dispersion functional `detTildeTN β h` evaluated at the
local field vector `localField J σ`. -/
theorem tildeTN_eq_detTildeTN (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    tildeTN J σ β h = detTildeTN β h (localField J σ) := by
  rfl

/-- Unweighted empirical local-field dispersion
$T_V(\sigma) = |V|^{-2} \sum_{i, j \in V} (m_i(\sigma) - m_j(\sigma))^2$ (Section 1.2, line 152).
-/
noncomputable def unweightedTN (J : Matrix V V ℝ) (σ : V → Bool) : ℝ :=
  (1 / (Fintype.card V : ℝ) ^ 2) *
    ∑ i : V, ∑ j : V, (localField J σ i - localField J σ j) ^ 2

/-- Definitional unfolding of `unweightedTN`. -/
theorem unweightedTN_def (J : Matrix V V ℝ) (σ : V → Bool) :
    unweightedTN J σ =
      (1 / (Fintype.card V : ℝ) ^ 2) *
        ∑ i : V, ∑ j : V, (localField J σ i - localField J σ j) ^ 2 := by
  rfl

/-- Nonnegativity of $\widetilde{T}_V(\beta, h \mid \sigma) \ge 0$. -/
theorem tildeTN_nonneg (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    0 ≤ tildeTN J σ β h := by
  rw [tildeTN_eq_detTildeTN]
  exact detTildeTN_nonneg β h (localField J σ)

/-- Nonnegativity of $T_V(\sigma) \ge 0$. -/
theorem unweightedTN_nonneg (J : Matrix V V ℝ) (σ : V → Bool) :
    0 ≤ unweightedTN J σ := by
  rw [unweightedTN_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Pointwise dominance $\widetilde{T}_V(\beta, h \mid \sigma) \le T_V(\sigma)$ since
$0 < \theta_i \le 1$. -/
theorem tildeTN_le_unweightedTN (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    tildeTN J σ β h ≤ unweightedTN J σ := by
  rw [tildeTN_def, unweightedTN_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    (by positivity)
  have h1 : sechSq J σ β h i * sechSq J σ β h j ≤ 1 := by
    have hi := sechSq_le_one J σ β h i
    have hj := sechSq_le_one J σ β h j
    have hip := (sechSq_pos J σ β h i).le
    have hjp := (sechSq_pos J σ β h j).le
    nlinarith
  nlinarith [sq_nonneg (localField J σ i - localField J σ j)]

/-- Maximum pseudolikelihood estimator predicate (`eq:MPLE`, lines 185–189): a parameter pair
$(\hat{\beta}, \hat{h}) \in \mathbb{R}^2$ is the MPLE for spin sample $\sigma$ if it is the unique
solution in $\mathbb{R}^2$ to the bivariate score equation
$(S(\beta, h \mid \sigma), Q(\beta, h \mid \sigma)) = (0, 0)$. -/
def IsMPLE (J : Matrix V V ℝ) (σ : V → Bool) (p : ℝ × ℝ) : Prop :=
  (scoreBeta J σ p.1 p.2 = 0 ∧ scoreField J σ p.1 p.2 = 0) ∧
    ∀ q : ℝ × ℝ, scoreBeta J σ q.1 q.2 = 0 ∧ scoreField J σ q.1 q.2 = 0 → q = p

/-- Definitional unfolding of `IsMPLE`. -/
theorem isMPLE_def (J : Matrix V V ℝ) (σ : V → Bool) (p : ℝ × ℝ) :
    IsMPLE J σ p =
      ((scoreBeta J σ p.1 p.2 = 0 ∧ scoreField J σ p.1 p.2 = 0) ∧
        ∀ q : ℝ × ℝ, scoreBeta J σ q.1 q.2 = 0 ∧ scoreField J σ q.1 q.2 = 0 → q = p) := by
  rfl

@[simp, grind =]
theorem isMPLE_iff (J : Matrix V V ℝ) (σ : V → Bool) (p : ℝ × ℝ) :
    IsMPLE J σ p ↔
      (scoreBeta J σ p.1 p.2 = 0 ∧ scoreField J σ p.1 p.2 = 0) ∧
        ∀ q : ℝ × ℝ, scoreBeta J σ q.1 q.2 = 0 ∧ scoreField J σ q.1 q.2 = 0 → q = p := by
  exact Iff.rfl

/-- Canonical totalized choice of the MPLE $(\hat{\beta}(\sigma), \hat{h}(\sigma)) \in
\mathbb{R}^2$: returns the unique solution to `(S, Q) = (0, 0)` when it exists, and `(0, 0)`
otherwise. -/
noncomputable def mple (J : Matrix V V ℝ) (σ : V → Bool) : ℝ × ℝ := by
  classical
  exact if h : ∃ p : ℝ × ℝ, IsMPLE J σ p then h.choose else (0, 0)

/-- When the MPLE exists for `(J, σ)`, `mple J σ` satisfies `IsMPLE J σ (mple J σ)`. -/
theorem isMPLE_mple {J : Matrix V V ℝ} {σ : V → Bool} (h : ∃ p : ℝ × ℝ, IsMPLE J σ p) :
    IsMPLE J σ (mple J σ) := by
  classical
  dsimp only [mple]
  split_ifs
  exact h.choose_spec

/-- Whenever `p` is the MPLE for `(J, σ)`, `mple J σ = p`. -/
theorem mple_eq_of_isMPLE {J : Matrix V V ℝ} {σ : V → Bool} {p : ℝ × ℝ}
    (hp : IsMPLE J σ p) : mple J σ = p := by
  have hspec := isMPLE_mple ⟨p, hp⟩
  exact hp.2 (mple J σ) hspec.1

end PseudolikelihoodDefs

end Papers.arxiv_2406_10760
