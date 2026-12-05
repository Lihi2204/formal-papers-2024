module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue Yu, Adam J. Thorpe, Jesse Milzman, David Fridovich-Keil, and Ufuk Topcu,
"Sensing Resource Allocation Against Data-Poisoning Attacks in Traffic Routing",
arXiv:2404.02876 (v1), https://arxiv.org/abs/2404.02876v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_02876.Routing
public import Papers.arxiv_2404_02876.SensorAllocation
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensing Observations, Likelihood-Weighted Routing, and Zip-Code Attack Model

This module formalizes Section 3.4 (`selection/optimal_routing.tex`)
and the mathematical attack-model specification of Section 4.1
(`experiments/experiments.tex`) of Yu, Thorpe, Milzman,
Fridovich-Keil, and Topcu, *Sensing Resource Allocation Against Data-Poisoning Attacks in Traffic
Routing* (`arXiv:2404.02876v1`).

## Main declarations

* `Papers.arxiv_2404_02876.sensedLinks`, `Papers.arxiv_2404_02876.sensingMatrix`,
  `Papers.arxiv_2404_02876.map_sensingMatrix_multivariateGaussian`:
  the set of sensed links $\mathcal{M} = \{k \mid \exists j, k \in \mathcal{L}_j \wedge
  x_j^\star = 1\}$, the sensing selection matrix $E \in \{0, 1\}^{n_m \times n_l}$ mapping the
  full attack vector $a$ to observations $o = E a$, and the proof that
  $o \sim \mathcal{N}(E \mu^i, E \mathrm{diag}(\sigma^i \odot \sigma^i) E^\top)$.
* `Papers.arxiv_2404_02876.attackLikelihood`, `Papers.arxiv_2404_02876.likelihoodWeight`,
  `Papers.arxiv_2404_02876.attackLikelihood_eq_multivariateGaussianPDFReal`,
  `Papers.arxiv_2404_02876.likelihoodWeight_pos`,
  `Papers.arxiv_2404_02876.sum_likelihoodWeight_eq_one`:
  the exact multivariate Gaussian observation likelihood and its
  normalized posterior weights $\omega^i > 0$ summing to $1$ (under a uniform prior over attack
  types), verified to match `TauCeti.Probability.multivariateGaussianPDFReal` and the paper's
  normalized likelihood formula (with the repaired inverse covariance in the Mahalanobis quadratic
  form).
* `Papers.arxiv_2404_02876.postSensingObjective`,
  `Papers.arxiv_2404_02876.IsPostSensingOptimalFlow`,
  `Papers.arxiv_2404_02876.exists_isPostSensingOptimalFlow`,
  `Papers.arxiv_2404_02876.unique_linkFlow_of_isPostSensingOptimalFlow`,
  `Papers.arxiv_2404_02876.postSensingObjective_eq_systemOptimal_of_all_sensed`,
  `Papers.arxiv_2404_02876.postSensingObjective_eq_bestResponse_of_none_sensed_and_point_weight`:
  the post-sensing routing optimization problem, strict
  convexity of its objective on the nonnegative link-flow orthant under `fHat_j - a_j ≥ 0` on
  sensed links and `μ_j^i ≤ fHat_j` on unsensed links, existence of optimal flows, uniqueness of
  optimal link flows, and exact boundary reductions when $\mathcal{M} = \mathcal{L}$ (full sensing
  recovers the ground-truth system-optimal problem `\label{opt: routing}`) or when $\mathcal{M} =
  \emptyset$ and a single attack type has weight $1$ (recovers best-response routing
  `\label{opt: best response 2}`).
* `Papers.arxiv_2404_02876.subnetworkMaskMatrix`, `Papers.arxiv_2404_02876.zipCodeAttackMean`,
  `Papers.arxiv_2404_02876.zipCodeAttackStd`,
  `Papers.arxiv_2404_02876.zipCodeAttack_differenceEntry_eq_klDiv`:
  Section 4.1's subnetwork-localized attack model with
  $\mu^i = 30 N^i c$ and $\sigma^i = \frac{1}{10} c$, where common covariances make
  `differenceEntry` equal to the exact Gaussian KL divergence.

## Source correspondence

* `selection/optimal_routing.tex` (Equations 18--23):
  `sensedLinks`, `sensingMatrix`, `map_sensingMatrix_multivariateGaussian`, `attackLikelihood`,
  `attackLikelihood_eq_multivariateGaussianPDFReal`, `likelihoodWeight`, `likelihoodWeight_pos`,
  `sum_likelihoodWeight_eq_one`, `postSensingObjective`, `IsPostSensingOptimalFlow`,
  `exists_isPostSensingOptimalFlow`, `unique_linkFlow_of_isPostSensingOptimalFlow`,
  `postSensingObjective_eq_systemOptimal_of_all_sensed`.
* `experiments/experiments.tex` (Equations 24--25):
  `subnetworkMaskMatrix`, `zipCodeAttackMean`, `zipCodeAttackStd`,
  `zipCodeAttack_differenceEntry_eq_klDiv`.

## Formalization Notes

* `selection/optimal_routing.tex` line 9--12: the printed entry definition of the sensing matrix
  $E \in \mathbb{R}^{n_m \times n_l}$ writes `$E_{ij} = 1$ if $j \in \mathcal{M}$` (independent of
  row index $i$), which would make all rows identical and $E \mathrm{diag}(\sigma^i \odot
  \sigma^i) E^\top$ rank-$1$ (singular for $n_m \ge 2$), contradicting
  $\det(E \mathrm{diag}(\sigma^i \odot \sigma^i) E^\top) > 0$ in `\label{eqn: likelihood}`.
  Formalized cleanly as the row-indexed selection matrix `E_{k, j} = 1` iff `j` is the `k`-th
  link of $\mathcal{M}$ (analogous to `\label{eqn: selection matrix}`), and documented with a
  compiling counterexample in `README.md#formalization-notes`.
* `selection/optimal_routing.tex` line 35: writes
  `‖E μ^i - o‖^2_{Σ}` with subscript `Σ = E diag(σ^i ⊙ σ^i) Eᵀ` (standard convention in this
  paper's likelihood formula is the inverse-covariance Mahalanobis norm
  `(o - E μ^i)ᵀ Σ⁻¹ (o - E μ^i)` matching the multivariate Gaussian density).
* `experiments/experiments.tex` line 76--77: writes `$N^i_{ij} = 1$ if $i = j$ and $i \in
  \mathcal{L}^i$`, reusing the attack-type superscript `$i$` as the row index; formalized with
  distinct indices `N^i_{k l} = 1` iff `k = l` and `k ∈ L_i`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02876

open MeasureTheory ProbabilityTheory Real Set Matrix InformationTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

/-! ### 1. Sensed Links, Sensing Matrix `E`, and Observation Distribution -/

section SensingObservations

/-- The set of sensed links `M = {k | ∃ j, k ∈ L_j ∧ x_j = true}` induced by a binary subnetwork
allocation `x : Fin ng → Bool` (`selection/optimal_routing.tex:5`). -/
def sensedLinks {ng nl : ℕ} (subLinkSet : Fin ng → Finset (Fin nl)) (x : Fin ng → Bool) :
    Finset (Fin nl) :=
  by classical exact Finset.univ.filter fun k : Fin nl ↦ ∃ j : Fin ng, k ∈ subLinkSet j ∧ x j = true

lemma mem_sensedLinks_iff {ng nl : ℕ} (subLinkSet : Fin ng → Finset (Fin nl))
    (x : Fin ng → Bool) (k : Fin nl) :
    k ∈ sensedLinks subLinkSet x ↔ ∃ j : Fin ng, k ∈ subLinkSet j ∧ x j = true := by
  classical
  simp [sensedLinks]

/-- The row-indexed sensing selection matrix `E ∈ {0, 1}^{nm × nl}` selecting the `nm` distinct
sensed links enumerated by `sensedIdx : Fin nm → Fin nl`. -/
def sensingMatrix {nm nl : ℕ} (sensedIdx : Fin nm → Fin nl) : Matrix (Fin nm) (Fin nl) ℝ :=
  selectionMatrix sensedIdx

lemma sensingMatrix_def {nm nl : ℕ} (sensedIdx : Fin nm → Fin nl) :
    sensingMatrix sensedIdx = selectionMatrix sensedIdx := rfl

/-- If `a ~ N(μ, diag(σ ⊙ σ))` is the ground-truth attack vector, then the observed attack vector
`o = E a` has distribution `N(E μ, E diag(σ ⊙ σ) Eᵀ)` (`selection/optimal_routing.tex:21`). -/
theorem map_sensingMatrix_multivariateGaussian {nm nl : ℕ}
    (sensedIdx : Fin nm → Fin nl) (μ : EuclideanSpace ℝ (Fin nl)) (σ : Fin nl → ℝ) :
    (multivariateGaussian μ (Matrix.diagonal fun j ↦ (σ j) ^ 2)).map
        (fun a ↦ (sensingMatrix sensedIdx).toEuclideanLin a) =
      multivariateGaussian
        ((sensingMatrix sensedIdx).toEuclideanLin μ)
        (sensingMatrix sensedIdx * Matrix.diagonal (fun j ↦ (σ j) ^ 2) *
          (sensingMatrix sensedIdx)ᵀ) :=
  map_selectionMatrix_multivariateGaussian sensedIdx μ (fun j ↦ sq_nonneg (σ j))

/-- **Erratum witness for `selection/optimal_routing.tex:9-12`**: the literally printed matrix
`E_printed_{ij} = 1` if `j ∈ M` (independent of row index `i`) has identical rows and hence
produces a singular covariance matrix `E_printed * diag(σ²) * E_printedᵀ` with determinant `0`
whenever `|M| = 2`, making the denominator `√((2π)^{n_m} det(E diag(σ²) Eᵀ))` in
`\label{eqn: likelihood}` vanish. -/
theorem printedSensingMatrix_det_zero_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ (1 : ℝ))
    (E * D * Eᵀ).det = 0 := by
  dsimp only
  have hmul : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *
      (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))ᵀ = Matrix.of fun _ _ : Fin 2 ↦ (2 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [hmul, Matrix.det_fin_two]
  norm_num

end SensingObservations

/-! ### 2. Gaussian Observation Likelihood and Posterior Weights -/

section LikelihoodWeights

/-- The multivariate Gaussian observation likelihood of observing `o ∈ ℝ^{nm}` under attack type
`(μ, σ)` through sensing matrix `E = sensingMatrix sensedIdx`, matching the density of
`N(E μ, E diag(σ ⊙ σ) Eᵀ)`. -/
noncomputable def attackLikelihood {nm nl : ℕ} (sensedIdx : Fin nm → Fin nl)
    (μ : EuclideanSpace ℝ (Fin nl)) (σ : Fin nl → ℝ) (o : EuclideanSpace ℝ (Fin nm)) : ℝ :=
  let E := sensingMatrix sensedIdx
  let S := E * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * Eᵀ
  let mean := E.toEuclideanLin μ
  Real.exp (-(1 / 2 : ℝ) * ⟪o - mean, S⁻¹.toEuclideanLin (o - mean)⟫) /
    Real.sqrt ((2 * π) ^ nm * S.det)

/-- Under an injective sensing enumeration and strictly positive standard deviations `σ > 0`, the
observed covariance matrix `S = E diag(σ ⊙ σ) Eᵀ` is positive definite. -/
theorem sensedCov_posDef {nm nl : ℕ} {sensedIdx : Fin nm → Fin nl}
    (hidx : Function.Injective sensedIdx) {σ : Fin nl → ℝ} (hσ : ∀ j, 0 < σ j) :
    (sensingMatrix sensedIdx * Matrix.diagonal (fun j ↦ (σ j) ^ 2) *
      (sensingMatrix sensedIdx)ᵀ).PosDef :=
  subnetworkCov_posDef hidx fun j ↦ sq_pos_of_pos (hσ j)

/-- Exact identification of `attackLikelihood` with
`TauCeti.Probability.multivariateGaussianPDFReal` evaluated at the observation `o` for the
projected Gaussian `N(E μ, E diag(σ ⊙ σ) Eᵀ)`. -/
theorem attackLikelihood_eq_multivariateGaussianPDFReal {nm nl : ℕ}
    {sensedIdx : Fin nm → Fin nl} (hidx : Function.Injective sensedIdx)
    (μ : EuclideanSpace ℝ (Fin nl)) {σ : Fin nl → ℝ} (hσ : ∀ j, 0 < σ j)
    (o : EuclideanSpace ℝ (Fin nm)) :
    attackLikelihood sensedIdx μ σ o =
      multivariateGaussianPDFReal
        ((sensingMatrix sensedIdx).toEuclideanLin μ)
        (sensingMatrix sensedIdx * Matrix.diagonal (fun j ↦ (σ j) ^ 2) *
          (sensingMatrix sensedIdx)ᵀ) o := by
  set E := sensingMatrix sensedIdx
  set S := E * Matrix.diagonal (fun j ↦ (σ j) ^ 2) * Eᵀ
  set mean := E.toEuclideanLin μ
  have hS : S.PosDef := sensedCov_posDef hidx hσ
  have hdet : 0 < S.det := hS.det_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  unfold attackLikelihood
  dsimp only [E, S, mean]
  rw [multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  have hsqrt : Real.sqrt ((2 * π) ^ nm * S.det) =
      (2 * π) ^ ((nm : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (2 * π) nm, ← Real.rpow_mul h2pi.le]
    ring_nf
  have hpow1 : (2 * π) ^ (-(nm : ℝ) / 2) = ((2 * π) ^ ((nm : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg h2pi.le]
  have hpow2 : S.det ^ (-(1 : ℝ) / 2) = (S.det ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hdet.le]
  have hexp : -(1 / 2 : ℝ) * ⟪o - mean, S⁻¹.toEuclideanLin (o - mean)⟫ =
      -⟪o - mean, S⁻¹.toEuclideanLin (o - mean)⟫ / 2 := by ring
  rw [hsqrt, hpow1, hpow2, hexp, div_eq_mul_inv, mul_inv]
  ring

/-- The observation likelihood is strictly positive whenever `sensedIdx` is injective
and `σ > 0`. -/
theorem attackLikelihood_pos {nm nl : ℕ} {sensedIdx : Fin nm → Fin nl}
    (hidx : Function.Injective sensedIdx) (μ : EuclideanSpace ℝ (Fin nl))
    {σ : Fin nl → ℝ} (hσ : ∀ j, 0 < σ j) (o : EuclideanSpace ℝ (Fin nm)) :
    0 < attackLikelihood sensedIdx μ σ o := by
  rw [attackLikelihood_eq_multivariateGaussianPDFReal hidx μ hσ o]
  exact multivariateGaussianPDFReal_pos (sensedCov_posDef hidx hσ).det_pos _ _

/-- Normalized posterior likelihood weights `ω^i`:
$$\omega^i = \frac{p(o \mid i)}{\sum_{k=1}^{n_a} p(o \mid k)}.$$ -/
noncomputable def likelihoodWeight {na nm nl : ℕ} (sensedIdx : Fin nm → Fin nl)
    (μ : Fin na → EuclideanSpace ℝ (Fin nl)) (σ : Fin na → Fin nl → ℝ)
    (o : EuclideanSpace ℝ (Fin nm)) (i : Fin na) : ℝ :=
  attackLikelihood sensedIdx (μ i) (σ i) o /
    ∑ k : Fin na, attackLikelihood sensedIdx (μ k) (σ k) o

/-- Every likelihood weight `ω^i` is strictly positive when `n_a > 0`,
`sensedIdx` is injective, and all `σ^i > 0`. -/
theorem likelihoodWeight_pos {na nm nl : ℕ} {sensedIdx : Fin nm → Fin nl}
    (hidx : Function.Injective sensedIdx)
    (μ : Fin na → EuclideanSpace ℝ (Fin nl)) {σ : Fin na → Fin nl → ℝ}
    (hσ : ∀ i j, 0 < σ i j) (o : EuclideanSpace ℝ (Fin nm)) (i : Fin na) :
    0 < likelihoodWeight sensedIdx μ σ o i := by
  unfold likelihoodWeight
  have hnum : 0 < attackLikelihood sensedIdx (μ i) (σ i) o :=
    attackLikelihood_pos hidx (μ i) (hσ i) o
  have hden : 0 < ∑ k : Fin na, attackLikelihood sensedIdx (μ k) (σ k) o :=
    Finset.sum_pos (fun k _ ↦ attackLikelihood_pos hidx (μ k) (hσ k) o)
      ⟨i, Finset.mem_univ i⟩
  exact div_pos hnum hden

/-- The likelihood weights sum to `1` (`selection/optimal_routing.tex:33`) whenever `n_a > 0`,
`sensedIdx` is injective, and all `σ^i > 0`. -/
theorem sum_likelihoodWeight_eq_one {na nm nl : ℕ} (hna : 0 < na)
    {sensedIdx : Fin nm → Fin nl} (hidx : Function.Injective sensedIdx)
    (μ : Fin na → EuclideanSpace ℝ (Fin nl)) {σ : Fin na → Fin nl → ℝ}
    (hσ : ∀ i j, 0 < σ i j) (o : EuclideanSpace ℝ (Fin nm)) :
    ∑ i : Fin na, likelihoodWeight sensedIdx μ σ o i = 1 := by
  unfold likelihoodWeight
  rw [← Finset.sum_div]
  have hden : ∑ k : Fin na, attackLikelihood sensedIdx (μ k) (σ k) o ≠ 0 := by
    have hpos : 0 < ∑ k : Fin na, attackLikelihood sensedIdx (μ k) (σ k) o :=
      Finset.sum_pos (fun k _ ↦ attackLikelihood_pos hidx (μ k) (hσ k) o)
        ⟨⟨0, hna⟩, Finset.mem_univ _⟩
    exact hpos.ne'
  exact div_self hden

end LikelihoodWeights

/-! ### 3. Post-Sensing Optimal Routing Problem -/

section PostSensingRouting

variable {na nl : ℕ}

/-- The post-sensing routing objective:
$$\sum_{j \in \mathcal{M}} y_j \, \phi_j(y_j + \hat{f}_j - a_j)
  + \sum_{j \in \mathcal{L} \setminus \mathcal{M}}
    \sum_{i=1}^{n_a} \omega^i y_j \, \psi_j^i(y_j).$$ -/
noncomputable def postSensingObjective (M : Finset (Fin nl))
    (b w c fHat a : Fin nl → ℝ) (μ σ : Fin na → Fin nl → ℝ) (ω : Fin na → ℝ)
    (y : Fin nl → ℝ) : ℝ :=
  (∑ j ∈ M, bprLinkTotalCost (b j) (w j) (c j) (fHat j - a j) (y j)) +
    ∑ j ∈ Finset.univ \ M,
      ∑ i : Fin na, ω i *
        expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ i j) (σ i j) (y j)

lemma postSensingObjective_def (M : Finset (Fin nl))
    (b w c fHat a : Fin nl → ℝ) (μ σ : Fin na → Fin nl → ℝ) (ω : Fin na → ℝ)
    (y : Fin nl → ℝ) :
    postSensingObjective M b w c fHat a μ σ ω y =
      (∑ j ∈ M, bprLinkTotalCost (b j) (w j) (c j) (fHat j - a j) (y j)) +
        ∑ j ∈ Finset.univ \ M,
          ∑ i : Fin na, ω i *
            expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ i j) (σ i j) (y j) := rfl

/-- When all links are sensed (`M = Finset.univ`), the post-sensing objective reduces identically
to the ground-truth system-optimal routing objective `\label{opt: routing}` with true ambient flow
`f = fHat - a`. -/
theorem postSensingObjective_eq_systemOptimal_of_all_sensed
    (b w c fHat a : Fin nl → ℝ) (μ σ : Fin na → Fin nl → ℝ) (ω : Fin na → ℝ)
    (y : Fin nl → ℝ) :
    postSensingObjective Finset.univ b w c fHat a μ σ ω y =
      systemOptimalObjective b w c (fun j ↦ fHat j - a j) y := by
  rw [postSensingObjective_def, systemOptimalObjective_def]
  simp

/-- When no links are sensed (`M = ∅`) and the posterior weight concentrates on attack type `i₀`
(`ω i₀ = 1` and `ω i = 0` for `i ≠ i₀`), the post-sensing objective reduces identically to the
type-`i₀` best-response objective `\label{opt: best response 2}`. -/
theorem postSensingObjective_eq_bestResponse_of_none_sensed_and_point_weight
    (b w c fHat a : Fin nl → ℝ) (μ σ : Fin na → Fin nl → ℝ) (ω : Fin na → ℝ)
    (i₀ : Fin na) (hω₀ : ω i₀ = 1) (hω_ne : ∀ i, i ≠ i₀ → ω i = 0)
    (y : Fin nl → ℝ) :
    postSensingObjective ∅ b w c fHat a μ σ ω y =
      deterministicBestResponseObjective b w c fHat (μ i₀) (σ i₀) y := by
  rw [postSensingObjective_def, deterministicBestResponseObjective_def]
  simp only [Finset.sum_empty, zero_add, Finset.sdiff_empty]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i₀]
  · rw [hω₀, one_mul]
  · intro i _ hi
    rw [hω_ne i hi, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

/-- Continuity of `postSensingObjective` in the link flow vector `y`. -/
theorem continuous_postSensingObjective (M : Finset (Fin nl))
    (b w c fHat a : Fin nl → ℝ) (μ σ : Fin na → Fin nl → ℝ) (ω : Fin na → ℝ) :
    Continuous (fun y : Fin nl → ℝ ↦ postSensingObjective M b w c fHat a μ σ ω y) := by
  unfold postSensingObjective
  have h1 : ∀ j : Fin nl, Continuous
      (fun y : Fin nl → ℝ ↦ bprLinkTotalCost (b j) (w j) (c j) (fHat j - a j) (y j)) :=
    fun j ↦ (continuous_bprLinkTotalCost _ _ _ _).comp (continuous_apply j)
  have h2 : ∀ (j : Fin nl) (i : Fin na), Continuous
      (fun y : Fin nl → ℝ ↦ ω i *
        expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ i j) (σ i j) (y j)) :=
    fun j i ↦ continuous_const.mul
      ((continuous_expectedBprLinkTotalCost _ _ _ _ _ _).comp (continuous_apply j))
  fun_prop

section PostSensingOpt

variable {V D R : Type*} [Fintype R] [DecidableEq D]

/-- A pair `(y, z)` is an optimal post-sensing flow solution to `\label{opt: routing after sensing}`
if `z` is a feasible route flow, `y = F z`, and `(y, z)` minimizes `postSensingObjective`. -/
def IsPostSensingOptimalFlow {links : Fin nl → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) (M : Finset (Fin nl))
    (b w c fHat a : Fin nl → ℝ) (μ σ : Fin na → Fin nl → ℝ) (ω : Fin na → ℝ)
    (y : Fin nl → ℝ) (z : R → ℝ) : Prop :=
  z ∈ FeasibleRouteFlow routes d ∧
    y = (linkRouteIncidence routes).mulVec z ∧
    ∀ z' ∈ FeasibleRouteFlow routes d,
      postSensingObjective M b w c fHat a μ σ ω y ≤
        postSensingObjective M b w c fHat a μ σ ω ((linkRouteIncidence routes).mulVec z')

/-- Existence of an optimal post-sensing flow whenever the
feasible route flow polytope is nonempty. -/
theorem exists_isPostSensingOptimalFlow {links : Fin nl → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (d : D → ℝ)
    (M : Finset (Fin nl)) (b w c fHat a : Fin nl → ℝ)
    (μ σ : Fin na → Fin nl → ℝ) (ω : Fin na → ℝ)
    (hne : (FeasibleRouteFlow routes d).Nonempty) :
    ∃ y z, IsPostSensingOptimalFlow routes d M b w c fHat a μ σ ω y z := by
  have hlin : Continuous (fun z : R → ℝ ↦ (linkRouteIncidence routes).mulVec z) := by
    refine continuous_pi fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hcont : Continuous
      (fun z : R → ℝ ↦
        postSensingObjective M b w c fHat a μ σ ω ((linkRouteIncidence routes).mulVec z)) :=
    (continuous_postSensingObjective M b w c fHat a μ σ ω).comp hlin
  obtain ⟨z, hz_mem, hz_min⟩ :=
    (isCompact_feasibleRouteFlow routes d).exists_isMinOn hne hcont.continuousOn
  exact ⟨(linkRouteIncidence routes).mulVec z, z, hz_mem, rfl, fun z' hz' ↦ hz_min hz'⟩

/-- Per-link strict convexity helper for unsensed links in `postSensingObjective`. -/
private lemma strictConvexOn_weighted_expectedBprLinkTotalCost
    {na : ℕ} (hna : 0 < na) {b w c fHat : ℝ} (hw : 0 < w) (hc : 0 < c)
    {μ σ ω : Fin na → ℝ} (hμ : ∀ i, μ i ≤ fHat) (hω : ∀ i, 0 < ω i) :
    StrictConvexOn ℝ (Ici 0)
      (fun y : ℝ ↦ ∑ i : Fin na, ω i * expectedBprLinkTotalCost b w c fHat (μ i) (σ i) y) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin na)),
      ω i * expectedBprLinkTotalCost b w c fHat (μ i) (σ i) (a₁ • x + a₂ • y) ≤
      a₁ * (ω i * expectedBprLinkTotalCost b w c fHat (μ i) (σ i) x) +
        a₂ * (ω i * expectedBprLinkTotalCost b w c fHat (μ i) (σ i) y) := by
    intro i _
    have hsc := (strictConvexOn_expectedBprLinkTotalCost (b := b) hw hc (hμ i) (σ := σ i)).2
      hx hy hxy ha₁ ha₂ hsum
    have hmul := mul_lt_mul_of_pos_left hsc (hω i)
    simp only [smul_eq_mul] at hmul ⊢
    linarith
  have hlt0 :
      ω ⟨0, hna⟩ *
        expectedBprLinkTotalCost b w c fHat (μ ⟨0, hna⟩) (σ ⟨0, hna⟩) (a₁ • x + a₂ • y) <
      a₁ * (ω ⟨0, hna⟩ *
        expectedBprLinkTotalCost b w c fHat (μ ⟨0, hna⟩) (σ ⟨0, hna⟩) x) +
        a₂ * (ω ⟨0, hna⟩ *
          expectedBprLinkTotalCost b w c fHat (μ ⟨0, hna⟩) (σ ⟨0, hna⟩) y) := by
    have hsc := (strictConvexOn_expectedBprLinkTotalCost (b := b) hw hc (hμ ⟨0, hna⟩)
      (σ := σ ⟨0, hna⟩)).2 hx hy hxy ha₁ ha₂ hsum
    have hmul := mul_lt_mul_of_pos_left hsc (hω ⟨0, hna⟩)
    simp only [smul_eq_mul] at hmul ⊢
    linarith
  have hsum_rhs :
      a₁ • (∑ i : Fin na, ω i * expectedBprLinkTotalCost b w c fHat (μ i) (σ i) x) +
        a₂ • (∑ i : Fin na, ω i * expectedBprLinkTotalCost b w c fHat (μ i) (σ i) y) =
      ∑ i : Fin na,
        (a₁ * (ω i * expectedBprLinkTotalCost b w c fHat (μ i) (σ i) x) +
          a₂ * (ω i * expectedBprLinkTotalCost b w c fHat (μ i) (σ i) y)) := by
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_rhs]
  exact Finset.sum_lt_sum hle ⟨⟨0, hna⟩, Finset.mem_univ _, hlt0⟩

/-- Uniqueness of the optimal link flow vector `y` in the post-sensing routing problem
`\label{opt: routing after sensing}` under positive congestion weights `w > 0`, positive
capacities `c > 0`, nonnegative ground-truth ambient flows `fHat - a ≥ 0` on sensed links,
Assumption `\label{asp: Gaussian attack}` (`μ_j^i ≤ fHat_j`), and positive posterior weights
`ω^i > 0`. -/
theorem unique_linkFlow_of_isPostSensingOptimalFlow {links : Fin nl → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (d : D → ℝ)
    (hna : 0 < na) (M : Finset (Fin nl))
    (b w c fHat a : Fin nl → ℝ) (μ σ : Fin na → Fin nl → ℝ) (ω : Fin na → ℝ)
    (hw : ∀ j, 0 < w j) (hc : ∀ j, 0 < c j)
    (hf : ∀ j ∈ M, 0 ≤ fHat j - a j) (hμ : ∀ i j, μ i j ≤ fHat j) (hω : ∀ i, 0 < ω i)
    {y₁ y₂ : Fin nl → ℝ} {z₁ z₂ : R → ℝ}
    (h1 : IsPostSensingOptimalFlow routes d M b w c fHat a μ σ ω y₁ z₁)
    (h2 : IsPostSensingOptimalFlow routes d M b w c fHat a μ σ ω y₂ z₂) :
    y₁ = y₂ := by
  by_contra hne
  have hne_j : ∃ j₀ : Fin nl, y₁ j₀ ≠ y₂ j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne_j
  set zMid : R → ℝ := (2⁻¹ : ℝ) • z₁ + (2⁻¹ : ℝ) • z₂
  have hzMid : zMid ∈ FeasibleRouteFlow routes d :=
    convex_feasibleRouteFlow routes d h1.1 h2.1 (by norm_num) (by norm_num) (by norm_num)
  have hyMid : (linkRouteIncidence routes).mulVec zMid = (2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂ := by
    rw [h1.2.1, h2.2.1]
    ext j
    simp only [zMid, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hy1_nn : ∀ j, 0 ≤ y₁ j := by
    rw [h1.2.1]; exact linkFlow_nonneg_of_routeFlow_nonneg routes h1.1.2
  have hy2_nn : ∀ j, 0 ≤ y₂ j := by
    rw [h2.2.1]; exact linkFlow_nonneg_of_routeFlow_nonneg routes h2.1.2
  -- Rewrite postSensingObjective as a single sum over all links j : Fin nl.
  let g : Fin nl → ℝ → ℝ := fun j t ↦
    if j ∈ M then bprLinkTotalCost (b j) (w j) (c j) (fHat j - a j) t
    else ∑ i : Fin na, ω i * expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ i j) (σ i j) t
  have hobj_eq : ∀ y : Fin nl → ℝ,
      postSensingObjective M b w c fHat a μ σ ω y = ∑ j : Fin nl, g j (y j) := by
    intro y
    unfold postSensingObjective
    rw [← Finset.sum_add_sum_compl M (f := fun j ↦ g j (y j))]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [g, hj]
    · rw [Finset.compl_eq_univ_sdiff]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j ∉ M := (Finset.mem_sdiff.mp hj).2
      simp [g, hjM]
  have hg_sc : ∀ j : Fin nl, StrictConvexOn ℝ (Ici 0) (g j) := by
    intro j
    by_cases hj : j ∈ M
    · have hgj : g j = fun t ↦ bprLinkTotalCost (b j) (w j) (c j) (fHat j - a j) t := by
        funext t; simp [g, hj]
      rw [hgj]
      exact strictConvexOn_bprLinkTotalCost (hw j) (hc j) (hf j hj)
    · have hgj : g j = fun t ↦ ∑ i : Fin na, ω i *
          expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ i j) (σ i j) t := by
        funext t; simp [g, hj]
      rw [hgj]
      exact strictConvexOn_weighted_expectedBprLinkTotalCost hna (hw j) (hc j)
        (fun i ↦ hμ i j) hω
  have hstrict :
      postSensingObjective M b w c fHat a μ σ ω ((linkRouteIncidence routes).mulVec zMid) <
        2⁻¹ * postSensingObjective M b w c fHat a μ σ ω y₁ +
          2⁻¹ * postSensingObjective M b w c fHat a μ σ ω y₂ := by
    rw [hyMid, hobj_eq, hobj_eq, hobj_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have hstep := (hg_sc j).convexOn.2 (hy1_nn j) (hy2_nn j)
        (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
      simpa [smul_eq_mul] using hstep
    · have hstep := (hg_sc j₀).2 (hy1_nn j₀) (hy2_nn j₀) hj₀
        (show (0 : ℝ) < 2⁻¹ by norm_num) (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
      simpa [smul_eq_mul] using hstep
  have h1le := h1.2.2 zMid hzMid
  have h2le := h2.2.2 zMid hzMid
  linarith

end PostSensingOpt

end PostSensingRouting

/-! ### 4. Zip-Code Subnetwork-Localized Attack Model -/

section ZipCodeAttackModel

/-- The diagonal subnetwork mask matrix `N^i ∈ ℝ^{nl × nl}` (`experiments/experiments.tex:76`,
with distinct indices): `N^i_{k l} = 1` if `k = l` and `k ∈ L_i`, and `0` otherwise. -/
def subnetworkMaskMatrix {nl : ℕ} (subLinkSet : Finset (Fin nl)) : Matrix (Fin nl) (Fin nl) ℝ :=
  Matrix.diagonal fun k ↦ if k ∈ subLinkSet then (1 : ℝ) else 0

lemma subnetworkMaskMatrix_def {nl : ℕ} (subLinkSet : Finset (Fin nl)) :
    subnetworkMaskMatrix subLinkSet =
      Matrix.diagonal fun k ↦ if k ∈ subLinkSet then (1 : ℝ) else 0 := rfl

/-- Mean vector `μ^i = 30 N^i c` for the zip-code localized attack model. -/
def zipCodeAttackMean {nl : ℕ} (subLinkSet : Finset (Fin nl)) (c : Fin nl → ℝ) :
    EuclideanSpace ℝ (Fin nl) :=
  WithLp.toLp 2 ((30 : ℝ) • (subnetworkMaskMatrix subLinkSet).mulVec c)

/-- Standard-deviation vector `σ^i = (1 / 10) c` for the zip-code localized attack model. -/
noncomputable def zipCodeAttackStd {nl : ℕ} (c : Fin nl → ℝ) : Fin nl → ℝ :=
  fun j ↦ (1 / 10 : ℝ) * c j

/-- In the Section 4.1 zip-code attack model, every attack type
shares the same standard-deviation vector `σ^i = (1/10) c`; hence for any subnetwork `idx` and
any pair `(i, j)` of attack types, the difference-matrix entry `M_{(i,j), g}` agrees **exactly**
with the multivariate Gaussian KL divergence on that subnetwork. -/
theorem zipCodeAttack_differenceEntry_eq_klDiv {nl ns : ℕ}
    {idx : Fin ns → Fin nl} (hidx : Function.Injective idx)
    (L₁ L₂ : Finset (Fin nl)) {c : Fin nl → ℝ} (hc : ∀ k, 0 < c k) :
    let v : Fin nl → ℝ := fun k ↦ (zipCodeAttackStd c k) ^ 2
    differenceEntry
        (subnetworkMean idx (zipCodeAttackMean L₁ c))
        (subnetworkMean idx (zipCodeAttackMean L₂ c))
        (subnetworkCov idx v) (subnetworkCov idx v) =
      (klDiv
        (multivariateGaussian (subnetworkMean idx (zipCodeAttackMean L₁ c)) (subnetworkCov idx v))
        (multivariateGaussian (subnetworkMean idx (zipCodeAttackMean L₂ c))
          (subnetworkCov idx v))).toReal := by
  intro v
  have hv : ∀ k, 0 < v k := fun k ↦ by
    dsimp only [v, zipCodeAttackStd]
    have hck := hc k
    positivity
  exact differenceEntry_eq_klDiv_same_cov _ _ (subnetworkCov_posDef hidx hv)

end ZipCodeAttackModel

end Papers.arxiv_2404_02876
