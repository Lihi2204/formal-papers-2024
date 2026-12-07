module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2411_00979.SamplingAndVR

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.EquivFin

/-!
# Reinforcement Learning Policy Evaluation and Simplex–Simplex Matrix Games (`arXiv:2411.00979`)

Formalizes Sections 4.1 and 4.2 of compiled `arXiv:2411.00979v2` under standard Lean axioms:
1. **Policy evaluation in reinforcement learning (Section 4.1)**: induced policy Markov matrix
   `rlTransMatrix`, expected reward vector `rlRewardVec` bridged to
   `ProbabilityTheory.randPolicyBellmanOp` and `ProbabilityTheory.randPolicyValue`, joint
   stationary distribution `rlJointDist`, projected Bellman operator `rlOpG`, regularization
   transfer (`F = G - μ id`, `g(x) = (μ / 2) ‖x‖²`) to Stampacchia and Minty GMVIs, finite-sum
   decompositions (`rlSummand`, `rlActiveSummand`), repaired component Lipschitz and `Lpq` bounds,
   and counterexamples to two source discrepancies.
2. **Simplex–simplex matrix games (Section 4.2)**: stacked primal–dual carrier
   `EuclideanSpace ℝ (Fin d ⊕ Fin n)` (`mgPrimal`, `mgDual`, `mgPair`, `mgDom`, `mgOp`),
   skew-symmetry, monotonicity, saddle-point ↔ GMVI duality-gap bridge, stacked `ℓ₁`/`ℓ_∞` dual
   norm pair (`mgPrimalNorm`, `mgDualNorm`, `isDualNormPair_mgNorm`), product entropic potential
   `mgEntropy` (`1`-strong convexity, `log d + log n` uniform-start Bregman diameter), and
   `m = n + d` (`mgDecompND`) and `m = n` (`mgDecompN`) decompositions with exact `Lpq` bounds.

## Main declarations

- Section 4.1: `rlTransMatrix`, `isStochasticMatrix_rlTransMatrix`, `rlRewardVec`,
  `rl_randPolicyBellmanOp_eq`, `rl_randPolicyValue_eq_bellman`,
  `exists_rowStochastic_stationary_ne_mulVec`, `rlJointDist`, `rlJointDist_nonneg`,
  `sum_rlJointDist_eq_one`, `rlOpG`, `rl_opG_eq_zero_iff_isStampacchiaGMVISol`,
  `rl_opG_eq_zero_iff_isMintyGMVISol`, `rlSummand`, `rl_isFiniteSumDecomp_rlSummand`,
  `rlActiveSummand`, `rl_isFiniteSumDecomp_rlActiveSummand`, `exists_rl_lipschitz_formula_neg`,
  `isCompLipschitz_rlSummand`, `rl_isCompLipschitz_rlActiveSummand`,
  `rl_isLpqBound_and_Lpq_le_impProbQ`.
- Section 4.2: `mgPrimal`, `mgDual`, `mgPair`, `mgDom`, `mgOp`, `mg_inner_mgOp_sub_eq_zero`,
  `mg_isMonotoneOperatorOn_mgOp`, `mg_gmviGap_eq`, `mg_sSup_gmviGap_eq`,
  `mg_isMintyGMVISol_iff_isSaddlePointOn`, `mgPrimalNorm`, `mgDualNorm`, `isDualNormPair_mgNorm`,
  `mgEntropy`, `mg_isStronglyConvexWrt_mgEntropy`, `mg_bregmanDivergence_mgEntropy_uniform`,
  `mgDecompND`, `isFiniteSumDecomp_mgDecompND`, `mg_isLpqBound_and_Lpq_le_mgDecompND`,
  `mgDecompN`, `isFiniteSumDecomp_mgDecompN`, `mg_isLpqBound_and_Lpq_le_mgDecompN`.

## Source correspondence

Read against `main.tex` (lines 679–812, `arXiv:2411.00979v2`;
`\eqref{eq:RL-op}`, `\eqref{eq:RL-finite-sum}`, `\eqref{eq:matrix-games}`).

## Formalization notes

Two statement discrepancies in Section 4.1 (`arXiv:2411.00979v2`): `main.tex:687` writes `π = P π`
instead of `π = Pᵀ π` (`π ᵥ* P = π`) for row-stochastic `P`
(`exists_rowStochastic_stationary_ne_mulVec`), and `main.tex:707` states
`L_{s,s^+,a} = Π(s,s^+,a) (‖Φ(s)‖₂ ‖Φ(s) - β Φ(s^+)‖₂ - μ)` with `- μ` instead of `+ μ`
(`exists_rl_lipschitz_formula_neg`; repaired in `isCompLipschitz_rlSummand` and
`rl_isCompLipschitz_rlActiveSummand`).
-/

public section

open Filter Matrix ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2411_00979

section PolicyEvaluation

/-- Policy-induced Markov transition matrix `P(s, s^+) = ∑_a ν(s, a) p(s, s^+, a)`. -/
def rlTransMatrix {n N : ℕ} (pTrans : Fin n → Fin n → Fin N → ℝ)
    (ν : Fin n → Fin N → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun s sPlus ↦ ∑ a : Fin N, ν s a * pTrans s sPlus a
@[grind =] theorem rlTransMatrix_apply {n N : ℕ} (pTrans : Fin n → Fin n → Fin N → ℝ)
    (ν : Fin n → Fin N → ℝ) (s sPlus : Fin n) :
    rlTransMatrix pTrans ν s sPlus = ∑ a : Fin N, ν s a * pTrans s sPlus a := by rfl

/-- `rlTransMatrix pTrans ν` is row-stochastic when `ν(s, ·)` and `pTrans(s, ·, a)` are
probability distributions. -/
theorem isStochasticMatrix_rlTransMatrix {n N : ℕ} {pTrans : Fin n → Fin n → Fin N → ℝ}
    {ν : Fin n → Fin N → ℝ} (hν : ∀ s, IsProbDist (ν s))
    (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) :
    IsStochasticMatrix (rlTransMatrix pTrans ν) := by
  refine (isStochasticMatrix_iff _).mpr ⟨fun s sPlus ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg ((hν s).nonneg a) ((hp s a).nonneg sPlus), fun s ↦ ?_⟩
  simp only [rlTransMatrix_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hp s _).sum_eq_one, mul_one, (hν s).sum_eq_one]

/-- Expected single-step reward vector `R(s) = ∑_a ν(s, a) ∑_{s^+} p(s, s^+, a) r(s, s^+, a)`. -/
def rlRewardVec {n N : ℕ} (pTrans rTrans : Fin n → Fin n → Fin N → ℝ)
    (ν : Fin n → Fin N → ℝ) (s : Fin n) : ℝ :=
  ∑ a : Fin N, ν s a * ∑ sPlus : Fin n, pTrans s sPlus a * rTrans s sPlus a
@[grind =] theorem rlRewardVec_apply {n N : ℕ} (pTrans rTrans : Fin n → Fin n → Fin N → ℝ)
    (ν : Fin n → Fin N → ℝ) (s : Fin n) : rlRewardVec pTrans rTrans ν s =
      ∑ a : Fin N, ν s a * ∑ sPlus : Fin n, pTrans s sPlus a * rTrans s sPlus a := by rfl

/-- Bridge to `ProbabilityTheory.randPolicyBellmanOp`: when `P` and `πPol` realize `pTrans` and
`ν`, the randomized policy Bellman operator equals `v ↦ R + β P v`. -/
theorem rl_randPolicyBellmanOp_eq {n N : ℕ} (P : Fin n → Fin N → PMF (Fin n))
    (rTrans : Fin n → Fin n → Fin N → ℝ) (πPol : Fin n → PMF (Fin N)) (β : ℝ) (v : Fin n → ℝ)
    (s : Fin n) :
    let pTrans : Fin n → Fin n → Fin N → ℝ := fun s₀ sPlus a ↦ (P s₀ a sPlus).toReal
    let ν : Fin n → Fin N → ℝ := fun s₀ a ↦ (πPol s₀ a).toReal
    let rSA : Fin n → Fin N → ℝ :=
      fun s₀ a ↦ ∑ sPlus : Fin n, pTrans s₀ sPlus a * rTrans s₀ sPlus a
    randPolicyBellmanOp P rSA β πPol v s =
      rlRewardVec pTrans rTrans ν s + β * (rlTransMatrix pTrans ν *ᵥ v) s := by
  intro pTrans ν rSA; rw [randPolicyBellmanOp_apply]
  simp only [bellmanActionVal_def, mul_add, Finset.sum_add_distrib]; congr 1
  simp only [Matrix.mulVec, dotProduct, rlTransMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fixed-point Bellman identity `v - R - β (P *ᵥ v) = 0` for `ProbabilityTheory.randPolicyValue`
when `0 ≤ β < 1`. -/
theorem rl_randPolicyValue_eq_bellman {n N : ℕ} (P : Fin n → Fin N → PMF (Fin n))
    (rTrans : Fin n → Fin n → Fin N → ℝ) (πPol : Fin n → PMF (Fin N)) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : Fin n) :
    let pTrans : Fin n → Fin n → Fin N → ℝ := fun s₀ sPlus a ↦ (P s₀ a sPlus).toReal
    let ν : Fin n → Fin N → ℝ := fun s₀ a ↦ (πPol s₀ a).toReal
    let rSA : Fin n → Fin N → ℝ :=
      fun s₀ a ↦ ∑ sPlus : Fin n, pTrans s₀ sPlus a * rTrans s₀ sPlus a
    let v := randPolicyValue P rSA hβ₀ hβ₁ πPol
    v s - rlRewardVec pTrans rTrans ν s - β * (rlTransMatrix pTrans ν *ᵥ v) s = 0 := by
  intro pTrans ν rSA v
  have hfp := congr_fun (randPolicyBellmanOp_randPolicyValue P rSA hβ₀ hβ₁ πPol) s
  rw [rl_randPolicyBellmanOp_eq] at hfp; linarith

/-- Counterexample to `π = P π` for row-stochastic `P`: on `Fin 2`, `[[1/2, 1/2], [1, 0]]` has
unique stationary distribution `π = (2/3, 1/3)` (`π ᵥ* P = π`), yet `P *ᵥ π ≠ π`. -/
theorem exists_rowStochastic_stationary_ne_mulVec :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (π : Fin 2 → ℝ),
      IsStochasticMatrix P ∧ IsProbDist π ∧ IsStationaryMeasure P π ∧
      (∀ π', IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧ P *ᵥ π ≠ π := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (1 / 2 : ℝ) else if j = 0 then 1 else 0
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 3
  refine ⟨P, π,
    (isStochasticMatrix_iff P).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩,
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [π],
      by norm_num [π, Fin.sum_univ_two]⟩,
    (isStationaryMeasure_iff P π).mpr (by
      ext j; fin_cases j <;> norm_num [P, π, Matrix.vecMul, dotProduct, Fin.sum_univ_two]),
    fun π' hπ' hs' ↦ ?_, fun h ↦ ?_⟩
  · have hsum := hπ'.sum_eq_one; rw [Fin.sum_univ_two] at hsum
    have h1 := congr_fun ((isStationaryMeasure_iff P π').mp hs') 1
    simp only [P, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h1
    norm_num at h1; ext i; fin_cases i <;> simp only [π] <;> norm_num <;> linarith
  · have h0 := congr_fun h 0
    simp only [P, π, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h0
    norm_num at h0

/-- Joint stationary transition distribution `Π(s, s^+, a) = π(s) ν(s, a) p(s, s^+, a)`. -/
def rlJointDist {n N : ℕ} (pTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ)
    (πStat : Fin n → ℝ) (t : Fin n × Fin n × Fin N) : ℝ :=
  πStat t.1 * ν t.1 t.2.2 * pTrans t.1 t.2.1 t.2.2
@[grind =] theorem rlJointDist_apply {n N : ℕ} (pTrans : Fin n → Fin n → Fin N → ℝ)
    (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ) (s sPlus : Fin n) (a : Fin N) :
    rlJointDist pTrans ν πStat (s, sPlus, a) = πStat s * ν s a * pTrans s sPlus a := by rfl

/-- Pointwise nonnegativity of `rlJointDist`. -/
theorem rlJointDist_nonneg {n N : ℕ} {pTrans : Fin n → Fin n → Fin N → ℝ} {ν : Fin n → Fin N → ℝ}
    {πStat : Fin n → ℝ} (hπ : ∀ s, 0 ≤ πStat s) (hν : ∀ s a, 0 ≤ ν s a)
    (hp : ∀ s sPlus a, 0 ≤ pTrans s sPlus a) (t : Fin n × Fin n × Fin N) :
    0 ≤ rlJointDist pTrans ν πStat t :=
  mul_nonneg (mul_nonneg (hπ t.1) (hν t.1 t.2.2)) (hp t.1 t.2.1 t.2.2)

private lemma rl_sum_jointDist_snd {n N : ℕ} {pTrans : Fin n → Fin n → Fin N → ℝ}
    {ν : Fin n → Fin N → ℝ} (πStat : Fin n → ℝ) (hν : ∀ s, IsProbDist (ν s))
    (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) (s : Fin n) :
    ∑ sPlus : Fin n, ∑ a : Fin N, rlJointDist pTrans ν πStat (s, sPlus, a) = πStat s := by
  simp only [rlJointDist_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hp s _).sum_eq_one, mul_one, ← Finset.mul_sum, (hν s).sum_eq_one,
    mul_one]

/-- Total mass of `rlJointDist` equals `1` when `πStat`, `ν(s, ·)`, and `pTrans(s, ·, a)` are
probability distributions. -/
theorem sum_rlJointDist_eq_one {n N : ℕ} {pTrans : Fin n → Fin n → Fin N → ℝ}
    {ν : Fin n → Fin N → ℝ} {πStat : Fin n → ℝ} (hπ : IsProbDist πStat)
    (hν : ∀ s, IsProbDist (ν s)) (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) :
    ∑ t : Fin n × Fin n × Fin N, rlJointDist pTrans ν πStat t = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, rl_sum_jointDist_snd πStat hν hp]; exact hπ.sum_eq_one

/-- `rlJointDist` is a valid probability distribution on `Fin n × Fin n × Fin N`. -/
theorem rl_isProbDist_rlJointDist {n N : ℕ} {pTrans : Fin n → Fin n → Fin N → ℝ}
    {ν : Fin n → Fin N → ℝ} {πStat : Fin n → ℝ} (hπ : IsProbDist πStat)
    (hν : ∀ s, IsProbDist (ν s)) (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) :
    IsProbDist (rlJointDist pTrans ν πStat) :=
  isProbDist_iff.mpr ⟨rlJointDist_nonneg hπ.nonneg (fun s ↦ (hν s).nonneg)
    (fun s sPlus a ↦ (hp s a).nonneg sPlus), sum_rlJointDist_eq_one hπ hν hp⟩

/-- Projected Bellman operator `G(x) = Φᵀ M (Φ x - R - β P Φ x)`. -/
noncomputable def rlOpG {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ)
    (πStat : Fin n → ℝ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ s : Fin n, πStat s • ((⟪Φ s, x⟫_ℝ - rlRewardVec pTrans rTrans ν s -
    β * ∑ sPlus : Fin n, rlTransMatrix pTrans ν s sPlus * ⟪Φ sPlus, x⟫_ℝ) • Φ s)
theorem rlOpG_def {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β : ℝ) : rlOpG Φ pTrans rTrans ν πStat β = fun x ↦
      ∑ s : Fin n, πStat s • ((⟪Φ s, x⟫_ℝ - rlRewardVec pTrans rTrans ν s -
        β * ∑ sPlus : Fin n, rlTransMatrix pTrans ν s sPlus * ⟪Φ sPlus, x⟫_ℝ) • Φ s) := by rfl
@[grind =] theorem rlOpG_apply {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : rlOpG Φ pTrans rTrans ν πStat β x =
      ∑ s : Fin n, πStat s • ((⟪Φ s, x⟫_ℝ - rlRewardVec pTrans rTrans ν s -
        β * ∑ sPlus : Fin n, rlTransMatrix pTrans ν s sPlus * ⟪Φ sPlus, x⟫_ℝ) • Φ s) := by rfl

/-- If `s ↦ ⟪Φ s, xStar⟫_ℝ` equals `randPolicyValue`, then `xStar` is a zero of `rlOpG`. -/
theorem rl_opG_eq_zero_of_eq_randPolicyValue {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (P : Fin n → Fin N → PMF (Fin n)) (rTrans : Fin n → Fin n → Fin N → ℝ)
    (πPol : Fin n → PMF (Fin N)) (πStat : Fin n → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hrep : ∀ s : Fin n, ⟪Φ s, xStar⟫_ℝ = randPolicyValue P
      (fun s₀ a ↦ ∑ sPlus : Fin n, (P s₀ a sPlus).toReal * rTrans s₀ sPlus a) hβ₀ hβ₁ πPol s) :
    rlOpG Φ (fun s₀ sPlus a ↦ (P s₀ a sPlus).toReal) rTrans (fun s₀ a ↦ (πPol s₀ a).toReal)
      πStat β xStar = 0 := by
  rw [rlOpG_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hbell := rl_randPolicyValue_eq_bellman P rTrans πPol hβ₀ hβ₁ s
  simp only [hrep, Matrix.mulVec, dotProduct] at hbell ⊢; rw [hbell, zero_smul, smul_zero]

private lemma rl_quad_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) (μ : ℝ) (x xStar : E) :
    ⟪G xStar - μ • xStar, x - xStar⟫_ℝ + (μ / 2) * ‖x‖ ^ 2 - (μ / 2) * ‖xStar‖ ^ 2 =
      ⟪G xStar, x - xStar⟫_ℝ + (μ / 2) * ‖x - xStar‖ ^ 2 := by
  have h1 : ⟪xStar, x - xStar⟫_ℝ = ⟪x, xStar⟫_ℝ - ‖xStar‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [inner_sub_left, real_inner_smul_left, h1, norm_sub_sq_real]; ring

/-- **Regularization-transfer equivalence (Stampacchia)**: for `μ ≥ 0`, `F(x) = G(x) - μ x`, and
`g(x) = (μ / 2) ‖x‖²` on `Set.univ`, zeros of `rlOpG` coincide with Stampacchia GMVI solutions. -/
theorem rl_opG_eq_zero_iff_isStampacchiaGMVISol {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (xStar : EuclideanSpace ℝ (Fin d)) :
    rlOpG Φ pTrans rTrans ν πStat β xStar = 0 ↔
      IsStampacchiaGMVISol Set.univ (fun x ↦ rlOpG Φ pTrans rTrans ν πStat β x - μ • x)
        (fun x ↦ (μ / 2) * ‖x‖ ^ 2) xStar := by
  set G := rlOpG Φ pTrans rTrans ν πStat β; rw [isStampacchiaGMVISol_iff]
  refine ⟨fun h0 ↦ ⟨Set.mem_univ _, fun x _ ↦ by
      rw [rl_quad_id G μ x xStar, h0, inner_zero_left, zero_add]; positivity⟩, fun ⟨_, hst⟩ ↦ ?_⟩
  let t : ℝ := 1 / (μ + 1); have ht_pos : 0 < t := by positivity
  have hspec := hst (xStar - t • G xStar) (Set.mem_univ _)
  rw [rl_quad_id G μ (xStar - t • G xStar) xStar,
    show xStar - t • G xStar - xStar = (-t) • G xStar by module, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
    mul_pow] at hspec
  have hneg : -t + (μ / 2) * t ^ 2 < 0 := by
    rw [show -t + (μ / 2) * t ^ 2 = -(μ + 2) / (2 * (μ + 1) ^ 2) by
      dsimp only [t]; field_simp [(by linarith : μ + 1 ≠ 0)]; ring]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonneg_right (by linarith : 0 ≤ (-t + (μ / 2) * t ^ 2) * ‖G xStar‖ ^ 2) hneg)
    (sq_nonneg _)))

/-- **Regularization-transfer properties and Minty equivalence**: when `rlOpG` is `μ`-strongly
monotone (`0 ≤ μ`), `F(x) = rlOpG x - μ x` is monotone on `Set.univ`, `g(x) = (μ / 2) ‖x‖²` is
`μ`-strongly convex wrt `norm`, and `rlOpG xStar = 0 ↔ IsMintyGMVISol Set.univ F g xStar`. -/
theorem rl_opG_eq_zero_iff_isMintyGMVISol {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hsm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (rlOpG Φ pTrans rTrans ν πStat β)) :
    GameTheory.IsMonotoneOperatorOn Set.univ (fun x ↦ rlOpG Φ pTrans rTrans ν πStat β x - μ • x) ∧
      TauCeti.IsStronglyConvexWrt Set.univ (norm : EuclideanSpace ℝ (Fin d) → ℝ) μ
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖x‖ ^ 2) ∧
      ∀ xStar, rlOpG Φ pTrans rTrans ν πStat β xStar = 0 ↔
        IsMintyGMVISol Set.univ (fun x ↦ rlOpG Φ pTrans rTrans ν πStat β x - μ • x)
          (fun x ↦ (μ / 2) * ‖x‖ ^ 2) xStar := by
  set G := rlOpG Φ pTrans rTrans ν πStat β
  have hmono : GameTheory.IsMonotoneOperatorOn Set.univ (fun x ↦ G x - μ • x) :=
    GameTheory.isMonotoneOperatorOn_iff.mpr fun x hx y hy ↦ by
      have hs := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hsm) x hx y hy
      rw [show (G x - μ • x) - (G y - μ • y) = (G x - G y) - μ • (x - y) by module,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith
  have hsc : TauCeti.IsStronglyConvexWrt Set.univ
      (norm : EuclideanSpace ℝ (Fin d) → ℝ) μ (fun x ↦ (μ / 2) * ‖x‖ ^ 2) :=
    TauCeti.isStronglyConvexWrt_iff.mpr ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      obtain rfl : b = 1 - a := by linarith
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right]
      linarith [show (μ / 2) * (a ^ 2 * ‖x‖ ^ 2 + 2 * (a * ((1 - a) * ⟪x, y⟫_ℝ)) +
          (1 - a) ^ 2 * ‖y‖ ^ 2) = a * ((μ / 2) * ‖x‖ ^ 2) + (1 - a) * ((μ / 2) * ‖y‖ ^ 2) -
          a * (1 - a) * (μ / 2 * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2)) by ring]⟩
  have hcont : ContinuousOn (fun x ↦ G x - μ • x) Set.univ :=
    ((show Continuous G by simp only [G, rlOpG_def]; fun_prop).sub
      ((continuous_const_smul μ).comp continuous_id)).continuousOn
  refine ⟨hmono, hsc, fun xStar ↦ ?_⟩
  rw [rl_opG_eq_zero_iff_isStampacchiaGMVISol Φ pTrans rTrans ν πStat β hμ xStar]
  exact isStampacchiaGMVISol_iff_isMintyGMVISol convex_univ (hsc.convexOn hμ) hmono hcont

/-- Indexing equivalence `Fin n × Fin n × Fin N ≃ Fin (n * (n * N))` for RL transitions. -/
def rlTripleEquiv (n N : ℕ) : Fin n × Fin n × Fin N ≃ Fin (n * (n * N)) :=
  ((Equiv.refl (Fin n)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Individual `(s, s^+, a)` operator summand for RL policy evaluation. -/
noncomputable def rlSummandTriple {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (rTrans : Fin n → Fin n → Fin N → ℝ) (πJoint : Fin n × Fin n × Fin N → ℝ) (β μ : ℝ)
    (t : Fin n × Fin n × Fin N) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  πJoint t • ((⟪Φ t.1 - β • Φ t.2.1, x⟫_ℝ - rTrans t.1 t.2.1 t.2.2) • Φ t.1 - μ • x)
@[grind =] theorem rlSummandTriple_apply {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (rTrans : Fin n → Fin n → Fin N → ℝ) (πJoint : Fin n × Fin n × Fin N → ℝ) (β μ : ℝ)
    (s sPlus : Fin n) (a : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    rlSummandTriple Φ rTrans πJoint β μ (s, sPlus, a) x = πJoint (s, sPlus, a) •
      ((⟪Φ s - β • Φ sPlus, x⟫_ℝ - rTrans s sPlus a) • Φ s - μ • x) := by rfl

/-- Flattened finite-sum RL component operator `rlSummand` indexed by `Fin (n * (n * N))`. -/
noncomputable def rlSummand {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β μ : ℝ) (idx : Fin (n * (n * N))) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  rlSummandTriple Φ rTrans (rlJointDist pTrans ν πStat) β μ ((rlTripleEquiv n N).symm idx) x
@[grind =] theorem rlSummand_apply {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β μ : ℝ) (idx : Fin (n * (n * N))) (x : EuclideanSpace ℝ (Fin d)) :
    rlSummand Φ pTrans rTrans ν πStat β μ idx x = rlSummandTriple Φ rTrans
      (rlJointDist pTrans ν πStat) β μ ((rlTripleEquiv n N).symm idx) x := by rfl

private lemma rl_sum_summandTriple {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    {pTrans rTrans : Fin n → Fin n → Fin N → ℝ} {ν : Fin n → Fin N → ℝ} {πStat : Fin n → ℝ}
    (hπ : IsProbDist πStat) (hν : ∀ s, IsProbDist (ν s))
    (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) (β μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rlOpG Φ pTrans rTrans ν πStat β x - μ • x = ∑ t : Fin n × Fin n × Fin N,
      rlSummandTriple Φ rTrans (rlJointDist pTrans ν πStat) β μ t x := by
  have hsplit : ∀ t : Fin n × Fin n × Fin N,
      rlSummandTriple Φ rTrans (rlJointDist pTrans ν πStat) β μ t x =
        (rlJointDist pTrans ν πStat t *
          (⟪Φ t.1 - β • Φ t.2.1, x⟫_ℝ - rTrans t.1 t.2.1 t.2.2)) • Φ t.1 -
        rlJointDist pTrans ν πStat t • (μ • x) := fun ⟨s, sPlus, a⟩ ↦ by
    rw [rlSummandTriple_apply, smul_sub, smul_smul]
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_rlJointDist_eq_one hπ hν hp,
    one_smul]
  congr 1; rw [rlOpG_apply, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type, smul_smul]; dsimp only; simp_rw [← Finset.sum_smul]; congr 1
  have h1 : ∑ sPlus : Fin n, ∑ a : Fin N, rlJointDist pTrans ν πStat (s, sPlus, a) *
      (⟪Φ s - β • Φ sPlus, x⟫_ℝ - rTrans s sPlus a) =
      (∑ sPlus : Fin n, ∑ a : Fin N, rlJointDist pTrans ν πStat (s, sPlus, a)) * ⟪Φ s, x⟫_ℝ -
      β * (∑ sPlus : Fin n, (∑ a : Fin N, rlJointDist pTrans ν πStat (s, sPlus, a)) *
        ⟪Φ sPlus, x⟫_ℝ) -
      ∑ sPlus : Fin n, ∑ a : Fin N,
        rlJointDist pTrans ν πStat (s, sPlus, a) * rTrans s sPlus a := by
    simp only [inner_sub_left, real_inner_smul_left, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum]; congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ sPlus : Fin n, (∑ a : Fin N, rlJointDist pTrans ν πStat (s, sPlus, a)) *
      ⟪Φ sPlus, x⟫_ℝ =
      πStat s * ∑ sPlus : Fin n, rlTransMatrix pTrans ν s sPlus * ⟪Φ sPlus, x⟫_ℝ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun sPlus _ ↦ by
      simp only [rlJointDist_apply, rlTransMatrix_apply, mul_assoc, ← Finset.mul_sum]
  have h3 : ∑ sPlus : Fin n, ∑ a : Fin N,
      rlJointDist pTrans ν πStat (s, sPlus, a) * rTrans s sPlus a =
      πStat s * rlRewardVec pTrans rTrans ν s := by
    rw [Finset.sum_comm, rlRewardVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [rlJointDist_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, rl_sum_jointDist_snd πStat hν hp s, h2, h3]; ring

/-- Finite-sum decomposition over all `(s, s^+, a)` triples. -/
theorem rl_isFiniteSumDecomp_rlSummand {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    {pTrans rTrans : Fin n → Fin n → Fin N → ℝ} {ν : Fin n → Fin N → ℝ} {πStat : Fin n → ℝ}
    (hπ : IsProbDist πStat) (hν : ∀ s, IsProbDist (ν s))
    (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) (β μ : ℝ) :
    IsFiniteSumDecomp Set.univ (fun x ↦ rlOpG Φ pTrans rTrans ν πStat β x - μ • x)
      (rlSummand Φ pTrans rTrans ν πStat β μ) :=
  isFiniteSumDecomp_iff.mpr fun x _ ↦ by
    rw [← Equiv.sum_comp (rlTripleEquiv n N)]
    simpa only [rlSummand_apply, Equiv.symm_apply_apply] using
      rl_sum_summandTriple Φ hπ hν hp β μ x

/-- Active transition support `{ t | rlJointDist pTrans ν πStat t ≠ 0 }` of size `nnz(Π)`. -/
noncomputable def rlSupport {n N : ℕ} (pTrans : Fin n → Fin n → Fin N → ℝ)
    (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ) : Finset (Fin n × Fin n × Fin N) := by
  classical exact Finset.univ.filter (fun t ↦ rlJointDist pTrans ν πStat t ≠ 0)
@[simp, grind =] theorem rl_mem_rlSupport_iff {n N : ℕ} {pTrans : Fin n → Fin n → Fin N → ℝ}
    {ν : Fin n → Fin N → ℝ} {πStat : Fin n → ℝ} {t : Fin n × Fin n × Fin N} :
    t ∈ rlSupport pTrans ν πStat ↔ rlJointDist pTrans ν πStat t ≠ 0 := by
  classical simp [rlSupport]

/-- Active-support RL component operator indexed by `Fin (rlSupport ...).card` (`nnz(Π)`). -/
noncomputable def rlActiveSummand {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β μ : ℝ) (k : Fin (rlSupport pTrans ν πStat).card) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  rlSummandTriple Φ rTrans (rlJointDist pTrans ν πStat) β μ
    ((rlSupport pTrans ν πStat).equivFin.symm k).1 x
@[grind =] theorem rlActiveSummand_apply {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β μ : ℝ) (k : Fin (rlSupport pTrans ν πStat).card) (x : EuclideanSpace ℝ (Fin d)) :
    rlActiveSummand Φ pTrans rTrans ν πStat β μ k x = rlSummandTriple Φ rTrans
      (rlJointDist pTrans ν πStat) β μ ((rlSupport pTrans ν πStat).equivFin.symm k).1 x := by rfl

/-- Active-support finite-sum decomposition with `nnz(Π)` components. -/
theorem rl_isFiniteSumDecomp_rlActiveSummand {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    {pTrans rTrans : Fin n → Fin n → Fin N → ℝ} {ν : Fin n → Fin N → ℝ} {πStat : Fin n → ℝ}
    (hπ : IsProbDist πStat) (hν : ∀ s, IsProbDist (ν s))
    (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) (β μ : ℝ) :
    IsFiniteSumDecomp Set.univ (fun x ↦ rlOpG Φ pTrans rTrans ν πStat β x - μ • x)
      (rlActiveSummand Φ pTrans rTrans ν πStat β μ) := by
  refine isFiniteSumDecomp_iff.mpr fun x _ ↦ ?_
  rw [rl_sum_summandTriple Φ hπ hν hp β μ x, ← Equiv.sum_comp (rlSupport pTrans ν πStat).equivFin]
  simp only [rlActiveSummand_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_coe_sort (rlSupport pTrans ν πStat)
    (fun t ↦ rlSummandTriple Φ rTrans (rlJointDist pTrans ν πStat) β μ t x)]
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun ⟨s, sPlus, a⟩ _ ht ↦ ?_
  rw [rlSummandTriple_apply, by_contra fun hne ↦ ht (rl_mem_rlSupport_iff.mpr hne), zero_smul]

/-- Counterexample to the `- μ` sign typo in the RL component Lipschitz constant under all
standing hypotheses: on a two-state, single-action, one-dimensional MDP with uniform transitions
`p = 1/2`, unique stationary distribution `π = (1/2, 1/2)`, discount `β = 1/2`, and nonzero
features `Φ(0) = 1/4`, `Φ(1) = 1`, the projected Bellman operator equals `G(x) = (43/128) • x`
(hence is `μ`-strongly monotone with `μ = 43/128 > 0`), yet at `(0, 0, 0)` we have
`Π(0, 0, 0) = 1/4 > 0` and `Π(0, 0, 0) * (‖Φ 0‖ * ‖Φ 0 - β • Φ 0‖ - μ) = -39/512 < 0`, violating
the component Lipschitz bound at `x = 1`. -/
theorem exists_rl_lipschitz_formula_neg :
    ∃ (Φ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (pTrans rTrans : Fin 2 → Fin 2 → Fin 1 → ℝ) (ν : Fin 2 → Fin 1 → ℝ)
      (πStat : Fin 2 → ℝ) (β μ : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      IsProbDist πStat ∧ IsStationaryMeasure (rlTransMatrix pTrans ν) πStat ∧
      (∀ π', IsProbDist π' → IsStationaryMeasure (rlTransMatrix pTrans ν) π' → π' = πStat) ∧
      (∀ s, IsProbDist (ν s)) ∧ (∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) ∧
      0 < β ∧ β < 1 ∧ 0 < μ ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (rlOpG Φ pTrans rTrans ν πStat β) ∧
      (∀ s, Φ s ≠ 0) ∧ 0 < rlJointDist pTrans ν πStat (0, 0, 0) ∧ x ≠ 0 ∧
      rlJointDist pTrans ν πStat (0, 0, 0) * (‖Φ 0‖ * ‖Φ 0 - β • Φ 0‖ - μ) < 0 ∧
      rlJointDist pTrans ν πStat (0, 0, 0) * (‖Φ 0‖ * ‖Φ 0 - β • Φ 0‖ - μ) * ‖x - 0‖ <
        ‖rlSummand Φ pTrans rTrans ν πStat β μ 0 x -
          rlSummand Φ pTrans rTrans ν πStat β μ 0 0‖ := by
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun s ↦ WithLp.toLp 2 (fun _ ↦ if s = 0 then (1 / 4 : ℝ) else 1)
  let pTrans : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1 / 2
  let rTrans : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let ν : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let πStat : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let β : ℝ := 1 / 2
  let μ : ℝ := 43 / 128
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hP : ∀ s sPlus, rlTransMatrix pTrans ν s sPlus = 1 / 2 := fun s sPlus ↦ by
    simp [rlTransMatrix_apply, pTrans, ν]
  have hR : ∀ s, rlRewardVec pTrans rTrans ν s = 0 := fun s ↦ by
    simp [rlRewardVec_apply, rTrans]
  have hπProb : IsProbDist πStat :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [πStat], by norm_num [πStat, Fin.sum_univ_two]⟩
  have hStat : IsStationaryMeasure (rlTransMatrix pTrans ν) πStat :=
    (isStationaryMeasure_iff _ _).mpr <| by
      ext j
      simp [Matrix.vecMul, dotProduct, hP, πStat]
  have hStatUniq :
      ∀ π', IsProbDist π' → IsStationaryMeasure (rlTransMatrix pTrans ν) π' → π' = πStat := by
    intro π' hπ' hs'
    ext j
    have hj := congr_fun ((isStationaryMeasure_iff _ _).mp hs') j
    have hsum := hπ'.sum_eq_one
    simp only [Matrix.vecMul, dotProduct, hP, ← Finset.sum_mul, hsum, one_mul] at hj
    simpa [πStat] using hj.symm
  have hG : ∀ y : EuclideanSpace ℝ (Fin 1),
      rlOpG Φ pTrans rTrans ν πStat β y = μ • y := fun y ↦ by
    ext i
    fin_cases i
    simp only [rlOpG_apply, hR, hP, πStat, β, μ, Fin.sum_univ_two,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Φ, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring_nf
    rfl
  have hsm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ
      (rlOpG Φ pTrans rTrans ν πStat β) :=
    GameTheory.isStronglyMonotoneOperatorOn_iff.mpr fun u _ v _ ↦ by
      rw [hG u, hG v, ← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hΦ_ne : ∀ s, Φ s ≠ 0 := fun s h ↦ by
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    fin_cases s <;> norm_num [Φ] at h0
  have hx_ne : x ≠ 0 := fun h ↦ by
    simpa [x] using congr_fun (congrArg WithLp.ofLp h) 0
  have hΦ0_norm : ‖Φ 0‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [Φ]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hΦ0_sub_norm : ‖Φ 0 - β • Φ 0‖ = 1 / 8 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [Φ, β]
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hx_norm : ‖x - 0‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    norm_num [x]
  have hneg : rlJointDist pTrans ν πStat (0, 0, 0) * (‖Φ 0‖ * ‖Φ 0 - β • Φ 0‖ - μ) < 0 := by
    rw [rlJointDist_apply, hΦ0_norm, hΦ0_sub_norm]
    norm_num [pTrans, ν, πStat, μ]
  refine ⟨Φ, pTrans, rTrans, ν, πStat, β, μ, x, hπProb, hStat, hStatUniq,
    fun _ ↦ isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp [ν]⟩,
    fun _ _ ↦ isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [pTrans],
      by norm_num [pTrans, Fin.sum_univ_two]⟩,
    by norm_num [β], by norm_num [β], by norm_num [μ], hsm, hΦ_ne,
    by norm_num [rlJointDist_apply, pTrans, ν, πStat], hx_ne, hneg, ?_⟩
  rw [hx_norm, mul_one]
  exact lt_of_lt_of_le hneg (norm_nonneg _)

/-- Repaired RL component Lipschitz constant `Π(t) * (‖Φ(s)‖ * ‖Φ(s) - β Φ(s^+)‖ + μ)`. -/
noncomputable def rlLipConstTriple {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (πJoint : Fin n × Fin n × Fin N → ℝ) (β μ : ℝ) (t : Fin n × Fin n × Fin N) : ℝ :=
  πJoint t * (‖Φ t.1‖ * ‖Φ t.1 - β • Φ t.2.1‖ + μ)
@[grind =] theorem rlLipConstTriple_apply {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (πJoint : Fin n × Fin n × Fin N → ℝ) (β μ : ℝ) (s sPlus : Fin n) (a : Fin N) :
    rlLipConstTriple Φ πJoint β μ (s, sPlus, a) =
      πJoint (s, sPlus, a) * (‖Φ s‖ * ‖Φ s - β • Φ sPlus‖ + μ) := by rfl

/-- Repaired component Lipschitz vector on `Fin (n * (n * N))` for `rlSummand`. -/
noncomputable def rlLipConst {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β μ : ℝ) (idx : Fin (n * (n * N))) : ℝ :=
  rlLipConstTriple Φ (rlJointDist pTrans ν πStat) β μ ((rlTripleEquiv n N).symm idx)
@[grind =] theorem rlLipConst_apply {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β μ : ℝ) (idx : Fin (n * (n * N))) : rlLipConst Φ pTrans ν πStat β μ idx =
      rlLipConstTriple Φ (rlJointDist pTrans ν πStat) β μ ((rlTripleEquiv n N).symm idx) := by rfl

/-- Repaired active-support Lipschitz vector on `Fin (rlSupport ...).card`. -/
noncomputable def rlActiveLipConst {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β μ : ℝ) (k : Fin (rlSupport pTrans ν πStat).card) : ℝ :=
  rlLipConstTriple Φ (rlJointDist pTrans ν πStat) β μ
    ((rlSupport pTrans ν πStat).equivFin.symm k).1
@[grind =] theorem rlActiveLipConst_apply {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β μ : ℝ) (k : Fin (rlSupport pTrans ν πStat).card) :
    rlActiveLipConst Φ pTrans ν πStat β μ k = rlLipConstTriple Φ (rlJointDist pTrans ν πStat) β μ
      ((rlSupport pTrans ν πStat).equivFin.symm k).1 := by rfl

private lemma rl_norm_summandTriple_sub_le {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (rTrans : Fin n → Fin n → Fin N → ℝ) {πJoint : Fin n × Fin n × Fin N → ℝ}
    (β : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (t : Fin n × Fin n × Fin N) (hπt : 0 ≤ πJoint t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖rlSummandTriple Φ rTrans πJoint β μ t x - rlSummandTriple Φ rTrans πJoint β μ t y‖ ≤
      rlLipConstTriple Φ πJoint β μ t * ‖x - y‖ := by
  rcases t with ⟨s, sPlus, a⟩
  rw [show rlSummandTriple Φ rTrans πJoint β μ (s, sPlus, a) x -
      rlSummandTriple Φ rTrans πJoint β μ (s, sPlus, a) y =
      πJoint (s, sPlus, a) • (⟪Φ s - β • Φ sPlus, x - y⟫_ℝ • Φ s - μ • (x - y)) by
        simp only [rlSummandTriple_apply, inner_sub_right]; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hπt, rlLipConstTriple_apply, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hπt
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hμ]
  nlinarith [abs_real_inner_le_norm (Φ s - β • Φ sPlus) (x - y), norm_nonneg (Φ s)]

/-- Repaired component Lipschitz bound for `rlSummand` with `+ μ`. -/
theorem isCompLipschitz_rlSummand {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (hπ : ∀ s, 0 ≤ πStat s) (hν : ∀ s a, 0 ≤ ν s a)
    (hp : ∀ s sPlus a, 0 ≤ pTrans s sPlus a) :
    IsCompLipschitz Set.univ norm norm (rlSummand Φ pTrans rTrans ν πStat β μ)
      (rlLipConst Φ pTrans ν πStat β μ) :=
  isCompLipschitz_iff.mpr fun idx ↦
    let hπt := rlJointDist_nonneg hπ hν hp ((rlTripleEquiv n N).symm idx)
    ⟨mul_nonneg hπt (by positivity), fun x _ y _ ↦
      rl_norm_summandTriple_sub_le Φ rTrans β hμ _ hπt x y⟩

/-- Repaired component Lipschitz bound for active-support `rlActiveSummand` with `+ μ`. -/
theorem rl_isCompLipschitz_rlActiveSummand {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    (pTrans rTrans : Fin n → Fin n → Fin N → ℝ) (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ)
    (β : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (hπ : ∀ s, 0 ≤ πStat s) (hν : ∀ s a, 0 ≤ ν s a)
    (hp : ∀ s sPlus a, 0 ≤ pTrans s sPlus a) :
    IsCompLipschitz Set.univ norm norm (rlActiveSummand Φ pTrans rTrans ν πStat β μ)
      (rlActiveLipConst Φ pTrans ν πStat β μ) :=
  isCompLipschitz_iff.mpr fun k ↦
    let hπt := rlJointDist_nonneg hπ hν hp ((rlSupport pTrans ν πStat).equivFin.symm k).1
    ⟨mul_nonneg hπt (by positivity), fun x _ y _ ↦
      rl_norm_summandTriple_sub_le Φ rTrans β hμ _ hπt x y⟩

/-- Importance-sampling bound `Lpq ≤ 4 * ‖λ‖_{1/2}` for `rlActiveSummand` under `impProbQ`. -/
theorem rl_isLpqBound_and_Lpq_le_impProbQ {d n N : ℕ} (Φ : Fin n → EuclideanSpace ℝ (Fin d))
    {pTrans rTrans : Fin n → Fin n → Fin N → ℝ} {ν : Fin n → Fin N → ℝ} {πStat : Fin n → ℝ}
    (hπ : IsProbDist πStat) (hν : ∀ s, IsProbDist (ν s))
    (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a)) (β : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    let Lvec := rlActiveLipConst Φ pTrans ν πStat β μ
    IsLpqBound Set.univ norm norm (rlActiveSummand Φ pTrans rTrans ν πStat β μ)
        (impProbQ Lvec) (impProbQ Lvec) (4 * lhalfNormVec Lvec) ∧
      Lpq Set.univ norm norm (rlActiveSummand Φ pTrans rTrans ν πStat β μ)
        (impProbQ Lvec) (impProbQ Lvec) ≤ 4 * lhalfNormVec Lvec := by
  intro Lvec; obtain ⟨t₀, ht₀⟩ := (rl_isProbDist_rlJointDist hπ hν hp).exists_pos
  have hpos : ∃ k, 0 < Lvec k := ⟨(rlSupport pTrans ν πStat).equivFin
      ⟨t₀, rl_mem_rlSupport_iff.mpr ht₀.ne'⟩, by
    dsimp only [Lvec]; rw [rlActiveLipConst_apply, Equiv.symm_apply_apply]
    rcases t₀ with ⟨s, sPlus, a⟩; rw [rlLipConstTriple_apply]; exact mul_pos ht₀ (by positivity)⟩
  exact isLpqBound_and_Lpq_le_impProbQ_self_of_isCompLipschitz TauCeti.isDualNormPair_norm hpos
    (rl_isCompLipschitz_rlActiveSummand Φ pTrans rTrans ν πStat β hμ.le hπ.nonneg
      (fun s ↦ (hν s).nonneg) (fun s sPlus a ↦ (hp s a).nonneg sPlus))

end PolicyEvaluation

section MatrixGames

/-- Primal simplex projection `z : Fin d → ℝ` from `EuclideanSpace ℝ (Fin d ⊕ Fin n)`. -/
def mgPrimal {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : Fin d → ℝ := fun j ↦ x (Sum.inl j)
theorem mgPrimal_def {d n : ℕ} : mgPrimal (d := d) (n := n) = fun x j ↦ x (Sum.inl j) := by rfl
@[grind =] theorem mgPrimal_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (j : Fin d) : mgPrimal x j = x (Sum.inl j) := by rfl

/-- Dual simplex projection `y : Fin n → ℝ` from `EuclideanSpace ℝ (Fin d ⊕ Fin n)`. -/
def mgDual {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : Fin n → ℝ := fun i ↦ x (Sum.inr i)
theorem mgDual_def {d n : ℕ} : mgDual (d := d) (n := n) = fun x i ↦ x (Sum.inr i) := by rfl
@[grind =] theorem mgDual_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (i : Fin n) : mgDual x i = x (Sum.inr i) := by rfl

/-- Stacked primal–dual vector `(z, y)` in `EuclideanSpace ℝ (Fin d ⊕ Fin n)`. -/
def mgPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim z y)
theorem mgPair_def {d n : ℕ} :
    mgPair (d := d) (n := n) = fun z y ↦ WithLp.toLp 2 (Sum.elim z y) := by rfl
@[simp, grind =] theorem mgPrimal_mgPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) :
    mgPrimal (mgPair z y) = z := by rfl
@[simp, grind =] theorem mgDual_mgPair {d n : ℕ} (z : Fin d → ℝ) (y : Fin n → ℝ) :
    mgDual (mgPair z y) = y := by rfl
@[simp, grind =] theorem mgPair_mgPrimal_mgDual {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgPair (mgPrimal x) (mgDual x) = x := by ext k; cases k <;> rfl
@[simp, grind =] theorem mgPrimal_add {d n : ℕ} (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgPrimal (x + x') = mgPrimal x + mgPrimal x' := by rfl
@[simp, grind =] theorem mgDual_add {d n : ℕ} (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgDual (x + x') = mgDual x + mgDual x' := by rfl
@[simp, grind =] theorem mgPrimal_sub {d n : ℕ} (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgPrimal (x - x') = mgPrimal x - mgPrimal x' := by rfl
@[simp, grind =] theorem mgDual_sub {d n : ℕ} (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgDual (x - x') = mgDual x - mgDual x' := by rfl
@[simp, grind =] theorem mgPrimal_smul {d n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgPrimal (c • x) = c • mgPrimal x := by rfl
@[simp, grind =] theorem mgDual_smul {d n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgDual (c • x) = c • mgDual x := by rfl
@[simp, grind =] theorem mgPrimal_zero {d n : ℕ} :
    mgPrimal (0 : EuclideanSpace ℝ (Fin d ⊕ Fin n)) = 0 := by rfl
@[simp, grind =] theorem mgDual_zero {d n : ℕ} :
    mgDual (0 : EuclideanSpace ℝ (Fin d ⊕ Fin n)) = 0 := by rfl

private lemma mg_inner_eq {d n : ℕ} (u v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    ⟪u, v⟫_ℝ = dotProduct (mgPrimal u) (mgPrimal v) + dotProduct (mgDual u) (mgDual v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
  simp only [star_trivial, dotProduct, mgPrimal_apply, mgDual_apply, mul_comm]

/-- Product probability simplex domain `Δ^d × Δ^n` inside `EuclideanSpace ℝ (Fin d ⊕ Fin n)`. -/
def mgDom (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n)) :=
  { x | IsProbDist (mgPrimal x) ∧ IsProbDist (mgDual x) }
@[grind =] theorem mg_mem_mgDom_iff {d n : ℕ} {x : EuclideanSpace ℝ (Fin d ⊕ Fin n)} :
    x ∈ mgDom d n ↔ IsProbDist (mgPrimal x) ∧ IsProbDist (mgDual x) := Iff.rfl

/-- Convexity of `mgDom d n = Δ^d × Δ^n`. -/
theorem mg_convex_mgDom (d n : ℕ) : Convex ℝ (mgDom d n) := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨GameTheory.convex_isProbDist hx.1 hy.1 ha hb hab,
    GameTheory.convex_isProbDist hx.2 hy.2 ha hb hab⟩

/-- Skew-symmetric primal–dual matrix-game operator `F(z, y) = (Aᵀ y, -A z)`. -/
def mgOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin n) := mgPair (Aᵀ *ᵥ mgDual x) (-(A *ᵥ mgPrimal x))
theorem mgOp_def {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    mgOp A = fun x ↦ mgPair (Aᵀ *ᵥ mgDual x) (-(A *ᵥ mgPrimal x)) := by rfl
@[grind =] theorem mgOp_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgOp A x = mgPair (Aᵀ *ᵥ mgDual x) (-(A *ᵥ mgPrimal x)) := by rfl

/-- Skew-symmetry of `mgOp A`: `⟪mgOp A x - mgOp A x', x - x'⟫_ℝ = 0`. -/
theorem mg_inner_mgOp_sub_eq_zero {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ⟪mgOp A x - mgOp A x', x - x'⟫_ℝ = 0 := by
  rw [mg_inner_eq, mgPrimal_sub, mgDual_sub, mgPrimal_sub, mgDual_sub, mgOp_apply, mgOp_apply,
    mgPrimal_mgPair, mgPrimal_mgPair, mgDual_mgPair, mgDual_mgPair, ← Matrix.mulVec_sub,
    show -(A *ᵥ mgPrimal x) - -(A *ᵥ mgPrimal x') = -(A *ᵥ (mgPrimal x - mgPrimal x')) by
      rw [Matrix.mulVec_sub]; abel,
    neg_dotProduct, dotProduct_comm (Aᵀ *ᵥ (mgDual x - mgDual x')), Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm (A *ᵥ (mgPrimal x - mgPrimal x'))]; ring

/-- `mgOp A` is monotone on `mgDom d n` by skew-symmetry. -/
theorem mg_isMonotoneOperatorOn_mgOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    GameTheory.IsMonotoneOperatorOn (mgDom d n) (mgOp A) :=
  GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ by rw [mg_inner_mgOp_sub_eq_zero]

/-- Exact GMVI gap formula
`gmviGap (mgOp A) 0 xBar (mgPair z y) = y ⬝ᵥ (A *ᵥ zBar) - yBar ⬝ᵥ (A *ᵥ z)`. -/
theorem mg_gmviGap_eq {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (xBar : EuclideanSpace ℝ (Fin d ⊕ Fin n)) (z : Fin d → ℝ) (y : Fin n → ℝ) :
    gmviGap (mgOp A) 0 xBar (mgPair z y) =
      dotProduct y (A *ᵥ mgPrimal xBar) - dotProduct (mgDual xBar) (A *ᵥ z) := by
  rw [gmviGap_apply, Pi.zero_apply, Pi.zero_apply, sub_zero, add_zero, mg_inner_eq, mgOp_apply,
    mgPrimal_sub, mgDual_sub, mgPrimal_mgPair, mgPrimal_mgPair, mgDual_mgPair, mgDual_mgPair,
    neg_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (Aᵀ *ᵥ y),
    dotProduct_comm (Aᵀ *ᵥ y), Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.vecMul_transpose, dotProduct_comm (A *ᵥ mgPrimal xBar) y,
    dotProduct_comm (A *ᵥ z) (mgDual xBar), dotProduct_comm (A *ᵥ z) y]; ring

/-- **Saddle-point ↔ GMVI duality-gap identity**: for `d, n ≥ 1`, the supremum of `gmviGap` over
`mgDom d n` equals `sup_{y ∈ Δ^n} ⟨y, A zBar⟩ - inf_{z ∈ Δ^d} ⟨yBar, A z⟩`. -/
theorem mg_sSup_gmviGap_eq {d n : ℕ} [NeZero d] [NeZero n] (A : Matrix (Fin n) (Fin d) ℝ)
    (xBar : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    sSup ((fun u ↦ gmviGap (mgOp A) 0 xBar u) '' mgDom d n) =
      sSup ((fun y ↦ dotProduct y (A *ᵥ mgPrimal xBar)) '' { y : Fin n → ℝ | IsProbDist y }) -
        sInf ((fun z ↦ dotProduct (mgDual xBar) (A *ᵥ z)) ''
          { z : Fin d → ℝ | IsProbDist z }) := by
  let S_y := (fun y : Fin n → ℝ ↦ dotProduct y (A *ᵥ mgPrimal xBar)) '' { y | IsProbDist y }
  let S_z := (fun z : Fin d → ℝ ↦ dotProduct (mgDual xBar) (A *ᵥ z)) '' { z | IsProbDist z }
  have hne_d : ({ z : Fin d → ℝ | IsProbDist z }).Nonempty := GameTheory.nonempty_isProbDist
  have hne_n : ({ y : Fin n → ℝ | IsProbDist y }).Nonempty := GameTheory.nonempty_isProbDist
  have hbdd_y : BddAbove S_y := (GameTheory.isCompact_isProbDist.image
    (by simp only [dotProduct]; fun_prop)).bddAbove
  have hbdd_z : BddBelow S_z := (GameTheory.isCompact_isProbDist.image
    (by simp only [dotProduct, Matrix.mulVec]; fun_prop)).bddBelow
  have hne_dom : ((fun u ↦ gmviGap (mgOp A) 0 xBar u) '' mgDom d n).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hne_d; obtain ⟨y₀, hy₀⟩ := hne_n
    exact ⟨_, mgPair z₀ y₀, mg_mem_mgDom_iff.mpr ⟨hz₀, hy₀⟩, rfl⟩
  have hle_rhs : ∀ r ∈ (fun u ↦ gmviGap (mgOp A) 0 xBar u) '' mgDom d n,
      r ≤ sSup S_y - sInf S_z := by
    rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [← mgPair_mgPrimal_mgDual u, mg_gmviGap_eq]
    exact sub_le_sub (le_csSup hbdd_y ⟨mgDual u, hu.2, rfl⟩)
      (csInf_le hbdd_z ⟨mgPrimal u, hu.1, rfl⟩)
  refine le_antisymm (csSup_le hne_dom hle_rhs) ?_
  rw [sub_le_iff_le_add]; refine csSup_le (hne_n.image _) ?_; rintro _ ⟨y, hy, rfl⟩
  rw [← sub_le_iff_le_add']; refine le_csInf (hne_d.image _) ?_; rintro _ ⟨z, hz, rfl⟩
  have hgap : dotProduct y (A *ᵥ mgPrimal xBar) - dotProduct (mgDual xBar) (A *ᵥ z) ≤
      sSup ((fun u ↦ gmviGap (mgOp A) 0 xBar u) '' mgDom d n) := by
    rw [← mg_gmviGap_eq A xBar z y]
    exact le_csSup ⟨_, hle_rhs⟩ ⟨mgPair z y, mg_mem_mgDom_iff.mpr ⟨hz, hy⟩, rfl⟩
  linarith

/-- Minty GMVI solutions of `(mgDom d n, mgOp A, 0)` coincide with simplex–simplex saddle points
of `(z, y) ↦ y ⬝ᵥ (A *ᵥ z)`. -/
theorem mg_isMintyGMVISol_iff_isSaddlePointOn {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    IsMintyGMVISol (mgDom d n) (mgOp A) 0 xStar ↔
      xStar ∈ mgDom d n ∧
        IsSaddlePointOn { z : Fin d → ℝ | IsProbDist z } { y : Fin n → ℝ | IsProbDist y }
          (fun z y ↦ dotProduct y (A *ᵥ z)) (mgPrimal xStar) (mgDual xStar) := by
  rw [← isEpsGMVISol_zero_iff_isMintyGMVISol, isEpsGMVISol_iff]
  refine and_congr_right fun hxStar ↦ ⟨fun h z hz y hy ↦ ?_, fun hs u hu ↦ ?_⟩
  · have h1 := h (mgPair z (mgDual xStar)) (mg_mem_mgDom_iff.mpr ⟨hz, hxStar.2⟩)
    have h2 := h (mgPair (mgPrimal xStar) y) (mg_mem_mgDom_iff.mpr ⟨hxStar.1, hy⟩)
    rw [mg_gmviGap_eq] at h1 h2; linarith
  · rw [← mgPair_mgPrimal_mgDual u, mg_gmviGap_eq]
    linarith [hs (mgPrimal u) hu.1 (mgDual u) hu.2, hs (mgPrimal xStar) hxStar.1 (mgDual u) hu.2,
      hs (mgPrimal u) hu.1 (mgDual xStar) hxStar.2]

/-- Stacked primal–dual norm `‖(z, y)‖ = √(‖z‖₁² + ‖y‖₁²)`. -/
noncomputable def mgPrimalNorm {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  Real.sqrt (GameTheory.l1NormVec (mgPrimal x) ^ 2 + GameTheory.l1NormVec (mgDual x) ^ 2)
@[grind =] theorem mgPrimalNorm_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgPrimalNorm x = Real.sqrt
      (GameTheory.l1NormVec (mgPrimal x) ^ 2 + GameTheory.l1NormVec (mgDual x) ^ 2) := by rfl

/-- Dual stacked norm `‖(u, v)‖_* = √(‖u‖_∞² + ‖v‖_∞²)`. -/
noncomputable def mgDualNorm {d n : ℕ} (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  Real.sqrt (linftyNormVec (mgPrimal v) ^ 2 + linftyNormVec (mgDual v) ^ 2)
@[grind =] theorem mgDualNorm_apply {d n : ℕ} (v : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgDualNorm v = Real.sqrt (linftyNormVec (mgPrimal v) ^ 2 + linftyNormVec (mgDual v) ^ 2) := by
  rfl

private lemma mg_linftyNormVec_zero {m : ℕ} : linftyNormVec (0 : Fin m → ℝ) = 0 := by
  rw [linftyNormVec_def]; split_ifs with hne
  · refine le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ by simp) ?_
    obtain ⟨j, hj⟩ := hne; simpa using Finset.le_sup' (fun i : Fin m ↦ |(0 : Fin m → ℝ) i|) hj
  · rfl

private lemma mg_linftyNormVec_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    linftyNormVec (c • v) = |c| * linftyNormVec v := by
  rw [linftyNormVec_def, linftyNormVec_def]; split_ifs with hne
  · refine le_antisymm (Finset.sup'_le hne _ fun j _ ↦ ?_) ?_
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ j))
        (abs_nonneg c)
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ |v i|)
      rw [hj₀, ← abs_mul]; exact Finset.le_sup' (fun i ↦ |(c • v) i|) (Finset.mem_univ j₀)
  · simp

private lemma mg_dotProduct_le_l1_linfty {m : ℕ} (u v : Fin m → ℝ) :
    dotProduct u v ≤ GameTheory.l1NormVec u * linftyNormVec v := by
  rw [dotProduct, GameTheory.l1NormVec_apply, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_linftyNormVec v j) (abs_nonneg _)

private lemma mg_exists_linfty_dual {m : ℕ} (u : Fin m → ℝ) :
    ∃ v : Fin m → ℝ, linftyNormVec v ≤ 1 ∧ dotProduct u v = GameTheory.l1NormVec u := by
  classical
  refine ⟨fun j ↦ if 0 ≤ u j then 1 else -1, ?_, ?_⟩
  · rw [linftyNormVec_def]; split_ifs with hne
    · exact Finset.sup'_le hne _ fun _ _ ↦ by split_ifs <;> norm_num
    · exact zero_le_one
  · rw [dotProduct, GameTheory.l1NormVec_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.mp h)]

private lemma mg_exists_l1_dual {m : ℕ} (v : Fin m → ℝ) :
    ∃ u : Fin m → ℝ, GameTheory.l1NormVec u ≤ 1 ∧ dotProduct u v = linftyNormVec v := by
  classical
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, by simp [GameTheory.l1NormVec_apply], by simp [linftyNormVec_def]⟩
  · have : NeZero m := ⟨hm⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin m ↦ |v j|)
    let u : Fin m → ℝ := fun j ↦ if j = j₀ then (if 0 ≤ v j₀ then 1 else -1) else 0
    have hl1 : GameTheory.l1NormVec u = 1 := by
      rw [GameTheory.l1NormVec_apply, Finset.sum_eq_single j₀]
      · simp only [u, ite_true]; split_ifs <;> norm_num
      · intro j _ hj; simp [u, hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hlinf : linftyNormVec v = |v j₀| := le_antisymm
      (by
        rw [← hj₀, linftyNormVec_le_iff]
        exact fun k ↦ Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ k))
      (le_linftyNormVec v j₀)
    refine ⟨u, hl1.le, ?_⟩; rw [dotProduct, Finset.sum_eq_single j₀, hlinf]
    · simp only [u, ite_true]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    · intro j _ hj; simp [u, hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma mg_sqrt_pair_unit_le {a b r u₁ u₂ : ℝ} (hr : 0 < r) (hr_sq : a ^ 2 + b ^ 2 = r ^ 2)
    (hu₁ : 0 ≤ u₁) (hu₁_le : u₁ ≤ 1) (hu₂ : 0 ≤ u₂) (hu₂_le : u₂ ≤ 1) :
    Real.sqrt ((a / r * u₁) ^ 2 + (b / r * u₂) ^ 2) ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  have hab : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hr_sq, div_self (pow_ne_zero 2 hr.ne')]
  rw [mul_pow, mul_pow]
  nlinarith [pow_le_one₀ hu₁ hu₁_le (n := 2), sq_nonneg (a / r),
    pow_le_one₀ hu₂ hu₂_le (n := 2), sq_nonneg (b / r)]

/-- `mgPrimalNorm` and `mgDualNorm` form a dual-norm pair (`TauCeti.IsDualNormPair`). -/
theorem isDualNormPair_mgNorm {d n : ℕ} :
    TauCeti.IsDualNormPair (mgPrimalNorm (d := d) (n := n)) (mgDualNorm (d := d) (n := n)) := by
  refine TauCeti.IsDualNormPair.of_exists_dual_eq
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun c x ↦ by
      rw [mgPrimalNorm_apply, mgPrimalNorm_apply, mgPrimal_smul, mgDual_smul,
        GameTheory.l1NormVec_smul, GameTheory.l1NormVec_smul, mul_pow, mul_pow, ← mul_add,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)])
    (fun c v ↦ by
      rw [mgDualNorm_apply, mgDualNorm_apply, mgPrimal_smul, mgDual_smul, mg_linftyNormVec_smul,
        mg_linftyNormVec_smul, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (abs_nonneg c)])
    (fun x v ↦ by
      rw [mg_inner_eq, mgPrimalNorm_apply, mgDualNorm_apply]
      have hsq : (GameTheory.l1NormVec (mgPrimal x) * linftyNormVec (mgPrimal v) +
          GameTheory.l1NormVec (mgDual x) * linftyNormVec (mgDual v)) ^ 2 ≤
          (GameTheory.l1NormVec (mgPrimal x) ^ 2 + GameTheory.l1NormVec (mgDual x) ^ 2) *
          (linftyNormVec (mgPrimal v) ^ 2 + linftyNormVec (mgDual v) ^ 2) := by
        nlinarith [sq_nonneg (GameTheory.l1NormVec (mgPrimal x) * linftyNormVec (mgDual v) -
          GameTheory.l1NormVec (mgDual x) * linftyNormVec (mgPrimal v))]
      exact (add_le_add (mg_dotProduct_le_l1_linfty _ _) (mg_dotProduct_le_l1_linfty _ _)).trans
        (by rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le hsq))
    (fun x ↦ ?_) (fun v ↦ ?_)
  · by_cases h0 : mgPrimalNorm x = 0
    · exact ⟨0, by simp [mgDualNorm_apply, mg_linftyNormVec_zero], by rw [h0, inner_zero_right]⟩
    · have hpos : 0 < mgPrimalNorm x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      obtain ⟨vz, hvz_le, hvz_eq⟩ := mg_exists_linfty_dual (mgPrimal x)
      obtain ⟨vy, hvy_le, hvy_eq⟩ := mg_exists_linfty_dual (mgDual x)
      let r := mgPrimalNorm x
      let a := GameTheory.l1NormVec (mgPrimal x); let b := GameTheory.l1NormVec (mgDual x)
      have hr_sq : a ^ 2 + b ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
      refine ⟨mgPair ((a / r) • vz) ((b / r) • vy), ?_, ?_⟩
      · rw [mgDualNorm_apply, mgPrimal_mgPair, mgDual_mgPair, mg_linftyNormVec_smul,
          mg_linftyNormVec_smul,
          abs_of_nonneg (div_nonneg (GameTheory.l1NormVec_nonneg _) hpos.le),
          abs_of_nonneg (div_nonneg (GameTheory.l1NormVec_nonneg _) hpos.le)]
        exact mg_sqrt_pair_unit_le hpos hr_sq (linftyNormVec_nonneg _) hvz_le
          (linftyNormVec_nonneg _) hvy_le
      · rw [mg_inner_eq, mgPrimal_mgPair, mgDual_mgPair, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hvz_eq, hvy_eq]
        change a / r * a + b / r * b = r
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sq, ← sq, ← add_div, hr_sq, sq,
          mul_div_cancel_right₀ r hpos.ne']
  · by_cases h0 : mgDualNorm v = 0
    · exact ⟨0, by simp [mgPrimalNorm_apply], by rw [h0, inner_zero_left]⟩
    · have hpos : 0 < mgDualNorm v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      obtain ⟨uz, huz_le, huz_eq⟩ := mg_exists_l1_dual (mgPrimal v)
      obtain ⟨uy, huy_le, huy_eq⟩ := mg_exists_l1_dual (mgDual v)
      let r := mgDualNorm v
      let a := linftyNormVec (mgPrimal v); let b := linftyNormVec (mgDual v)
      have hr_sq : a ^ 2 + b ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
      refine ⟨mgPair ((a / r) • uz) ((b / r) • uy), ?_, ?_⟩
      · rw [mgPrimalNorm_apply, mgPrimal_mgPair, mgDual_mgPair, GameTheory.l1NormVec_smul,
          GameTheory.l1NormVec_smul, abs_of_nonneg (div_nonneg (linftyNormVec_nonneg _) hpos.le),
          abs_of_nonneg (div_nonneg (linftyNormVec_nonneg _) hpos.le)]
        exact mg_sqrt_pair_unit_le hpos hr_sq (GameTheory.l1NormVec_nonneg _) huz_le
          (GameTheory.l1NormVec_nonneg _) huy_le
      · rw [mg_inner_eq, mgPrimal_mgPair, mgDual_mgPair, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, huz_eq, huy_eq]
        change a / r * a + b / r * b = r
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sq, ← sq, ← add_div, hr_sq, sq,
          mul_div_cancel_right₀ r hpos.ne']

/-- Product entropic Bregman potential `ψ(z, y) = shiftedNegEntropy z + shiftedNegEntropy y`. -/
noncomputable def mgEntropy {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : ℝ :=
  GameTheory.shiftedNegEntropy (mgPrimal x) + GameTheory.shiftedNegEntropy (mgDual x)
theorem mgEntropy_def {d n : ℕ} : mgEntropy (d := d) (n := n) = fun x ↦
    GameTheory.shiftedNegEntropy (mgPrimal x) + GameTheory.shiftedNegEntropy (mgDual x) := by rfl
@[grind =] theorem mgEntropy_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgEntropy x =
      GameTheory.shiftedNegEntropy (mgPrimal x) + GameTheory.shiftedNegEntropy (mgDual x) := by
  rfl

/-- `mgEntropy` is `1`-strongly convex on `mgDom d n` with respect to `mgPrimalNorm`. -/
theorem mg_isStronglyConvexWrt_mgEntropy (d n : ℕ) :
    TauCeti.IsStronglyConvexWrt (mgDom d n) mgPrimalNorm 1 mgEntropy :=
  TauCeti.isStronglyConvexWrt_iff.mpr ⟨mg_convex_mgDom d n, fun x hx y hy a b ha hb hab ↦ by
    have h1 := (TauCeti.isStronglyConvexWrt_iff.mp
      GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy).2 hx.1 hy.1 ha hb hab
    have h2 := (TauCeti.isStronglyConvexWrt_iff.mp
      GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy).2 hx.2 hy.2 ha hb hab
    simp only [mgEntropy_apply, mgPrimal_add, mgDual_add, mgPrimal_smul, mgDual_smul,
      mgPrimalNorm_apply, mgPrimal_sub, mgDual_sub]
    rw [Real.sq_sqrt (by positivity)]; linarith⟩

/-- Uniform initial point `x₀ = (d⁻¹ 1_d, n⁻¹ 1_n)` in `mgDom d n`. -/
noncomputable def mgUniform (d n : ℕ) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  mgPair (fun _ ↦ (d : ℝ)⁻¹) (fun _ ↦ (n : ℝ)⁻¹)
theorem mgUniform_def (d n : ℕ) :
    mgUniform d n = mgPair (fun _ ↦ (d : ℝ)⁻¹) (fun _ ↦ (n : ℝ)⁻¹) := by rfl
theorem mg_mem_mgDom_mgUniform (d n : ℕ) [NeZero d] [NeZero n] : mgUniform d n ∈ mgDom d n := by
  rw [mg_mem_mgDom_iff, mgUniform_def, mgPrimal_mgPair, mgDual_mgPair]; exact ⟨by simp, by simp⟩

/-- Exact Bregman divergence and `log d + log n` diameter bound at `mgUniform d n`: for every
`x ∈ mgDom d n`, `bregmanDivergence mgEntropy x (mgUniform d n) = mgEntropy x ≤ log d + log n`. -/
theorem mg_bregmanDivergence_mgEntropy_uniform {d n : ℕ} [NeZero d] [NeZero n]
    {x : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hx : x ∈ mgDom d n) :
    bregmanDivergence mgEntropy x (mgUniform d n) = mgEntropy x ∧
      bregmanDivergence mgEntropy x (mgUniform d n) ≤ Real.log (d : ℝ) + Real.log (n : ℝ) := by
  let x₀ := mgUniform d n
  have hd_ne : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
  let Lz : EuclideanSpace ℝ (Fin d ⊕ Fin n) →L[ℝ] ℝ :=
    ∑ j : Fin d, (Real.log (d : ℝ)⁻¹ + 1) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)
  let Ly : EuclideanSpace ℝ (Fin d ⊕ Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, (Real.log (n : ℝ)⁻¹ + 1) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)
  have hf_z : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      ∑ j : Fin d, w (Sum.inl j) * Real.log (w (Sum.inl j))) Lz x₀ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (d : ℝ)⁻¹ + 1)
        (x₀ (Sum.inl j)) := Real.hasDerivAt_mul_log hd_ne
    exact h1.comp_hasFDerivAt x₀ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).hasFDerivAt
  have hf_y : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      ∑ i : Fin n, w (Sum.inr i) * Real.log (w (Sum.inr i))) Ly x₀ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (n : ℝ)⁻¹ + 1)
        (x₀ (Sum.inr i)) := Real.hasDerivAt_mul_log hn_ne
    exact h1.comp_hasFDerivAt x₀ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)).hasFDerivAt
  have hf_ent : HasFDerivAt mgEntropy (Lz + Ly) x₀ := by
    rw [show mgEntropy (d := d) (n := n) = fun w ↦
      ((∑ j : Fin d, w (Sum.inl j) * Real.log (w (Sum.inl j))) + Real.log (d : ℝ)) +
      ((∑ i : Fin n, w (Sum.inr i) * Real.log (w (Sum.inr i))) + Real.log (n : ℝ)) by
        ext w
        simp [mgEntropy_apply, GameTheory.shiftedNegEntropy_apply, mgPrimal_apply, mgDual_apply]]
    exact (hf_z.add_const _).add (hf_y.add_const _)
  have hzero_ent : mgEntropy x₀ = 0 := by
    dsimp only [x₀]; rw [mgEntropy_apply, mgUniform_def, mgPrimal_mgPair, mgDual_mgPair]
    simpa using congrArg₂ (· + ·) (GameTheory.shiftedNegEntropy_uniform (A := Fin d))
      (GameTheory.shiftedNegEntropy_uniform (A := Fin n))
  have hLz : Lz (x - x₀) = 0 := by
    simp only [Lz, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply, WithLp.ofLp_sub, Pi.sub_apply,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    change (Real.log (d : ℝ)⁻¹ + 1) * ((∑ j, mgPrimal x j) - ∑ j, mgPrimal x₀ j) = 0
    rw [hx.1.sum_eq_one, (mg_mem_mgDom_mgUniform d n).1.sum_eq_one, sub_self, mul_zero]
  have hLy : Ly (x - x₀) = 0 := by
    simp only [Ly, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply, WithLp.ofLp_sub, Pi.sub_apply,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    change (Real.log (n : ℝ)⁻¹ + 1) * ((∑ i, mgDual x i) - ∑ i, mgDual x₀ i) = 0
    rw [hx.2.sum_eq_one, (mg_mem_mgDom_mgUniform d n).2.sum_eq_one, sub_self, mul_zero]
  have hbd : bregmanDivergence mgEntropy x x₀ = mgEntropy x := by
    rw [hf_ent.bregmanDivergence_eq x, hzero_ent, FunLike.coe_add, Pi.add_apply, hLz, hLy]; ring
  have h1 := GameTheory.shiftedNegEntropy_le_log_card hx.1
  have h2 := GameTheory.shiftedNegEntropy_le_log_card hx.2
  simp only [Fintype.card_fin] at h1 h2; exact ⟨hbd, by rw [hbd, mgEntropy_apply]; linarith⟩

/-- Decomposition 1 (`m = n + d`): rows `i : Fin n` act on the primal block via `y_i • A_{i:}`,
columns `j : Fin d` act on the dual block via `-(z_j • A_{:j})`. -/
def mgDecompND {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : Fin (n + d))
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  match finSumFinEquiv.symm k with
  | Sum.inl i => mgPair (mgDual x i • A i) 0
  | Sum.inr j => mgPair 0 (-(mgPrimal x j • fun i ↦ A i j))
theorem mgDecompND_def {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : mgDecompND A = fun k x ↦
    match finSumFinEquiv.symm k with
    | Sum.inl i => mgPair (mgDual x i • A i) 0
    | Sum.inr j => mgPair 0 (-(mgPrimal x j • fun i ↦ A i j)) := by rfl
@[simp, grind =] theorem mgDecompND_inl {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgDecompND A (Fin.castAdd d i) x = mgPair (mgDual x i • A i) 0 := by
  simp [mgDecompND_def, ← finSumFinEquiv_apply_left]
@[simp, grind =] theorem mgDecompND_inr {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
    mgDecompND A (Fin.natAdd n j) x = mgPair 0 (-(mgPrimal x j • fun i ↦ A i j)) := by
  simp [mgDecompND_def, ← finSumFinEquiv_apply_right]

/-- `mgDecompND A` is an exact finite-sum decomposition of `mgOp A` on `mgDom d n`. -/
theorem isFiniteSumDecomp_mgDecompND {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    IsFiniteSumDecomp (mgDom d n) (mgOp A) (mgDecompND A) := by
  rw [isFiniteSumDecomp_iff]; intro x _
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    mgDecompND_inl, mgDecompND_inr]
  ext k; cases k with
  | inl j =>
    simp [mgOp_apply, mgPair_def, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
  | inr i => simp [mgOp_apply, mgPair_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Stacked row/column `ℓ_∞` norm vector `(ρ_1, ..., ρ_n, σ_1, ..., σ_d)`. -/
def mgRowColNormVec {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : Fin (n + d)) : ℝ :=
  match finSumFinEquiv.symm k with
  | Sum.inl i => linftyNormVec (A i)
  | Sum.inr j => linftyNormVec (fun i ↦ A i j)
theorem mgRowColNormVec_def {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : mgRowColNormVec A = fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl i => linftyNormVec (A i)
    | Sum.inr j => linftyNormVec (fun i ↦ A i j) := by rfl
@[simp, grind =] theorem mgRowColNormVec_inl {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) : mgRowColNormVec A (Fin.castAdd d i) = linftyNormVec (A i) := by
  simp [mgRowColNormVec_def, ← finSumFinEquiv_apply_left]
@[simp, grind =] theorem mgRowColNormVec_inr {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (j : Fin d) : mgRowColNormVec A (Fin.natAdd n j) = linftyNormVec (fun i ↦ A i j) := by
  simp [mgRowColNormVec_def, ← finSumFinEquiv_apply_right]

/-- `2/3`-power importance sampling distribution `p_k = q_k ∝ ρσ_k^(2/3)` for `mgDecompND`. -/
noncomputable def mgProbND {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : Fin (n + d)) : ℝ :=
  mgRowColNormVec A k ^ ((2 : ℝ) / 3) / ∑ l : Fin (n + d), mgRowColNormVec A l ^ ((2 : ℝ) / 3)
@[grind =] theorem mgProbND_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (k : Fin (n + d)) : mgProbND A k = mgRowColNormVec A k ^ ((2 : ℝ) / 3) /
      ∑ l : Fin (n + d), mgRowColNormVec A l ^ ((2 : ℝ) / 3) := by rfl

/-- `mgProbND A` is a strictly positive probability distribution when all row and column norms of
`A` are positive (`n + d ≥ 1`). -/
theorem mg_isProbDist_mgProbND {d n : ℕ} [NeZero (n + d)] {A : Matrix (Fin n) (Fin d) ℝ}
    (hpos : ∀ k, 0 < mgRowColNormVec A k) : IsProbDist (mgProbND A) ∧ ∀ k, 0 < mgProbND A k := by
  have hsum : 0 < ∑ l : Fin (n + d), mgRowColNormVec A l ^ ((2 : ℝ) / 3) :=
    Finset.sum_pos (fun l _ ↦ Real.rpow_pos_of_pos (hpos l) _) Finset.univ_nonempty
  have hk : ∀ k, 0 < mgProbND A k := fun k ↦ div_pos (Real.rpow_pos_of_pos (hpos k) _) hsum
  exact ⟨isProbDist_iff.mpr ⟨fun k ↦ (hk k).le,
    by simp only [mgProbND_apply, ← Finset.sum_div, div_self hsum.ne']⟩, hk⟩

/-- **Exact `Lpq` bound for Decomposition 1 (`m = n + d`)**: under `p = q = mgProbND A`
(`∀ k, 0 < mgRowColNormVec A k`),
`IsLpqBound (mgDom d n) mgPrimalNorm mgDualNorm (mgDecompND A) p p (lpQuasiNormVec (2 / 3) ρσ)`
and `Lpq ≤ lpQuasiNormVec (2 / 3) ρσ`. -/
theorem mg_isLpqBound_and_Lpq_le_mgDecompND {d n : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hpos : ∀ k, 0 < mgRowColNormVec A k) :
    let ρσ := mgRowColNormVec A
    let p := mgProbND A
    IsLpqBound (mgDom d n) mgPrimalNorm mgDualNorm (mgDecompND A) p p
        (lpQuasiNormVec (2 / 3) ρσ) ∧
      Lpq (mgDom d n) mgPrimalNorm mgDualNorm (mgDecompND A) p p ≤
        lpQuasiNormVec (2 / 3) ρσ := by
  intro ρσ p; set C : ℝ := ∑ l : Fin (n + d), ρσ l ^ ((2 : ℝ) / 3)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (hpos l).le _
  have hnorm_sq : lpQuasiNormVec (2 / 3) ρσ ^ 2 = C ^ 3 := by
    rw [lpQuasiNormVec_apply, show (1 : ℝ) / (2 / 3 : ℝ) = (3 : ℝ) / 2 by norm_num,
      Finset.sum_congr rfl fun l _ ↦ by rw [abs_of_pos (hpos l)],
      ← Real.rpow_natCast, ← Real.rpow_mul hC_nn]; norm_num
  have hcoef : ∀ k : Fin (n + d), (p k * p k ^ 2)⁻¹ * ρσ k ^ 2 = C ^ 3 := fun k ↦ by
    have hk : 0 < ρσ k := hpos k
    have hrpow : (ρσ k ^ ((2 : ℝ) / 3)) ^ 3 = ρσ k ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
    have hpk3 : p k * p k ^ 2 = ρσ k ^ 2 / C ^ 3 := by
      change (ρσ k ^ ((2 : ℝ) / 3) / C) * (ρσ k ^ ((2 : ℝ) / 3) / C) ^ 2 = ρσ k ^ 2 / C ^ 3
      rw [show (ρσ k ^ ((2 : ℝ) / 3) / C) * (ρσ k ^ ((2 : ℝ) / 3) / C) ^ 2 =
        (ρσ k ^ ((2 : ℝ) / 3)) ^ 3 / C ^ 3 by ring, hrpow]
    rw [hpk3, inv_div, div_mul_cancel₀ _ (pow_ne_zero 2 hk.ne')]
  have hbound : IsLpqBound (mgDom d n) mgPrimalNorm mgDualNorm (mgDecompND A) p p
      (lpQuasiNormVec (2 / 3) ρσ) := by
    refine isLpqBound_iff.mpr ⟨lpQuasiNormVec_nonneg _ _, fun x _ x' _ ↦ ?_⟩
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hleft : ∀ i : Fin n,
        mgDualNorm (mgDecompND A (finSumFinEquiv (Sum.inl i)) x -
          mgDecompND A (finSumFinEquiv (Sum.inl i)) x') ^ 2 =
          ρσ (finSumFinEquiv (Sum.inl i)) ^ 2 * (mgDual x i - mgDual x' i) ^ 2 := fun i ↦ by
      rw [finSumFinEquiv_apply_left, mgDecompND_inl, mgDecompND_inl, mgDualNorm_apply,
        Real.sq_sqrt (by positivity), mgPrimal_sub, mgDual_sub]
      simp only [mgPrimal_mgPair, mgDual_mgPair, sub_self, mg_linftyNormVec_zero,
        zero_pow two_ne_zero, add_zero, ← sub_smul, mg_linftyNormVec_smul, mul_pow, sq_abs]
      dsimp only [ρσ]; rw [mgRowColNormVec_inl]; ring
    have hright : ∀ j : Fin d,
        mgDualNorm (mgDecompND A (finSumFinEquiv (Sum.inr j)) x -
          mgDecompND A (finSumFinEquiv (Sum.inr j)) x') ^ 2 =
          ρσ (finSumFinEquiv (Sum.inr j)) ^ 2 * (mgPrimal x j - mgPrimal x' j) ^ 2 := fun j ↦ by
      rw [finSumFinEquiv_apply_right, mgDecompND_inr, mgDecompND_inr, mgDualNorm_apply,
        Real.sq_sqrt (by positivity), mgPrimal_sub, mgDual_sub]
      simp only [mgPrimal_mgPair, mgDual_mgPair, sub_self, mg_linftyNormVec_zero,
        zero_pow two_ne_zero, zero_add]
      rw [show -(mgPrimal x j • fun i ↦ A i j) - -(mgPrimal x' j • fun i ↦ A i j) =
          (-(mgPrimal x j - mgPrimal x' j)) • fun i ↦ A i j by ext i; simp; ring,
        mg_linftyNormVec_smul, abs_neg, mul_pow, sq_abs]
      dsimp only [ρσ]; rw [mgRowColNormVec_inr]; ring
    simp_rw [hleft, hright, ← mul_assoc, hcoef, ← Finset.mul_sum, ← mul_add, hnorm_sq]
    rw [mgPrimalNorm_apply, Real.sq_sqrt (by positivity), mgPrimal_sub, mgDual_sub]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC_nn 3)
    have hy : ∑ i, (mgDual x i - mgDual x' i) ^ 2 ≤
        GameTheory.l1NormVec (mgDual x - mgDual x') ^ 2 := by
      simpa only [sq_l2NormVec, Pi.sub_apply] using pow_le_pow_left₀
        (l2NormVec_nonneg _) (l2NormVec_le_l1NormVec (mgDual x - mgDual x')) 2
    have hz : ∑ j, (mgPrimal x j - mgPrimal x' j) ^ 2 ≤
        GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2 := by
      simpa only [sq_l2NormVec, Pi.sub_apply] using pow_le_pow_left₀
        (l2NormVec_nonneg _) (l2NormVec_le_l1NormVec (mgPrimal x - mgPrimal x')) 2
    linarith
  exact ⟨hbound, (bddAbove_lpqRatioSet_of_isLpqBound hbound).2⟩

/-- Decomposition 2 (`m = n` row-only summands):
`F_j(z, y) = (y_j • A_{j:}, -(A_{j:}ᵀ z) e_j)`. -/
def mgDecompN {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : EuclideanSpace ℝ (Fin d ⊕ Fin n) := by
  classical
  exact mgPair (mgDual x j • A j) (fun i ↦ if i = j then -(dotProduct (A j) (mgPrimal x)) else 0)
@[grind =] theorem mgDecompN_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : mgDecompN A j x = mgPair (mgDual x j • A j)
      (fun i ↦ if i = j then -(dotProduct (A j) (mgPrimal x)) else 0) := by rfl

/-- `mgDecompN A` is an exact finite-sum decomposition of `mgOp A` on `mgDom d n`. -/
theorem isFiniteSumDecomp_mgDecompN {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    IsFiniteSumDecomp (mgDom d n) (mgOp A) (mgDecompN A) := by
  rw [isFiniteSumDecomp_iff]; intro x _; ext k; cases k with
  | inl c => simp [mgOp_apply, mgDecompN_apply, mgPair_def, Matrix.mulVec, dotProduct, mul_comm]
  | inr i => simp [mgOp_apply, mgDecompN_apply, mgPair_def, Matrix.mulVec]

/-- Row `ℓ_∞` norm vector `ρ_j = ‖A_{j:}‖_∞`. -/
def mgRowNormVec {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (j : Fin n) : ℝ := linftyNormVec (A j)
@[grind =] theorem mgRowNormVec_apply {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (j : Fin n) :
    mgRowNormVec A j = linftyNormVec (A j) := by rfl

/-- **Exact `Lpq` bound for Decomposition 2 (`m = n` rows)**: under `p = q = impProbP ρ`
(`p_j = √ρ_j / ∑_i √ρ_i`) with `∀ j, 0 < ρ_j`,
`IsLpqBound (mgDom d n) mgPrimalNorm mgDualNorm (mgDecompN A) p p (lhalfNormVec ρ)` and
`Lpq ≤ lhalfNormVec ρ`. -/
theorem mg_isLpqBound_and_Lpq_le_mgDecompN {d n : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hpos : ∀ j, 0 < mgRowNormVec A j) :
    let ρ := mgRowNormVec A
    let p := impProbP ρ
    IsLpqBound (mgDom d n) mgPrimalNorm mgDualNorm (mgDecompN A) p p (lhalfNormVec ρ) ∧
      Lpq (mgDom d n) mgPrimalNorm mgDualNorm (mgDecompN A) p p ≤ lhalfNormVec ρ := by
  intro ρ p; set S : ℝ := ∑ i : Fin n, Real.sqrt (ρ i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hlhalf_eq : lhalfNormVec ρ = S ^ 2 := lhalfNormVec_of_nonneg fun j ↦ (hpos j).le
  have hcoef : ∀ j : Fin n, (p j * p j ^ 2)⁻¹ * ρ j ^ 2 = p j * S ^ 4 := fun j ↦ by
    have hj : 0 < ρ j := hpos j
    have hS_pos : 0 < S := sum_sqrt_pos_of_exists_pos ⟨j, hj⟩
    have hsq : Real.sqrt (ρ j) ^ 4 = ρ j ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hj.le]
    rw [show p j = Real.sqrt (ρ j) / S from impProbP_apply ρ j]
    field_simp [hS_pos.ne', (Real.sqrt_pos.mpr hj).ne']; nlinarith [hsq]
  have hbound : IsLpqBound (mgDom d n) mgPrimalNorm mgDualNorm (mgDecompN A) p p
      (lhalfNormVec ρ) := by
    refine isLpqBound_iff.mpr ⟨lhalfNormVec_nonneg _, fun x _ x' _ ↦ ?_⟩
    have hterm : ∀ j : Fin n, mgDualNorm (mgDecompN A j x - mgDecompN A j x') ^ 2 =
        ρ j ^ 2 * (mgDual x j - mgDual x' j) ^ 2 +
          dotProduct (A j) (mgPrimal x - mgPrimal x') ^ 2 := fun j ↦ by
      rw [mgDecompN_apply, mgDecompN_apply, mgDualNorm_apply, Real.sq_sqrt (by positivity),
        mgPrimal_sub, mgDual_sub]
      simp only [mgPrimal_mgPair, mgDual_mgPair, ← sub_smul, mg_linftyNormVec_smul, mul_pow,
        sq_abs]; congr 1
      · dsimp only [ρ]; rw [mgRowNormVec_apply]; ring
      · set c : ℝ := dotProduct (A j) (mgPrimal x - mgPrimal x')
        have hvec : (fun i ↦ if i = j then -dotProduct (A j) (mgPrimal x) else 0) -
            (fun i ↦ if i = j then -dotProduct (A j) (mgPrimal x') else 0) =
            fun i ↦ if i = j then -c else 0 := by
          ext i; simp only [Pi.sub_apply, c, dotProduct_sub]; split_ifs <;> ring
        have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
        have hlinf : linftyNormVec (fun i : Fin n ↦ if i = j then -c else 0) = |c| := le_antisymm
          (linftyNormVec_le_iff.mpr fun i ↦ by split_ifs <;> simp)
          (by simpa using le_linftyNormVec (fun i : Fin n ↦ if i = j then -c else 0) j)
        rw [hvec, hlinf, sq_abs]
    have hholder : ∀ j : Fin n, dotProduct (A j) (mgPrimal x - mgPrimal x') ^ 2 ≤
        ρ j ^ 2 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2 := fun j ↦ by
      have habs : |dotProduct (A j) (mgPrimal x - mgPrimal x')| ≤
          ρ j * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') := by
        rw [dotProduct, GameTheory.l1NormVec_apply, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_linftyNormVec (A j) c) (abs_nonneg _)
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum_p_le : ∑ j : Fin n, p j ≤ 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · exact (sum_impProbP_eq_one ⟨⟨0, Nat.pos_of_ne_zero hn⟩, hpos _⟩).le
    have h1 : ∀ j : Fin n,
        (p j * p j ^ 2)⁻¹ * mgDualNorm (mgDecompN A j x - mgDecompN A j x') ^ 2 ≤
          S ^ 4 * (mgDual x j - mgDual x' j) ^ 2 +
            p j * S ^ 4 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2 := fun j ↦ by
      have hw_nn : 0 ≤ (p j * p j ^ 2)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg (impProbP_nonneg ρ j) (sq_nonneg _))
      have hp1 : p j ≤ 1 := (isProbDist_impProbP ⟨j, hpos j⟩).le_one j
      calc (p j * p j ^ 2)⁻¹ * mgDualNorm (mgDecompN A j x - mgDecompN A j x') ^ 2
        _ ≤ (p j * p j ^ 2)⁻¹ * (ρ j ^ 2 * (mgDual x j - mgDual x' j) ^ 2 +
              ρ j ^ 2 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2) := by
            rw [hterm j]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hholder j)) hw_nn
        _ = (p j * S ^ 4) * (mgDual x j - mgDual x' j) ^ 2 +
              p j * S ^ 4 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2 := by
            rw [show (p j * p j ^ 2)⁻¹ * (ρ j ^ 2 * (mgDual x j - mgDual x' j) ^ 2 +
                ρ j ^ 2 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2) =
                ((p j * p j ^ 2)⁻¹ * ρ j ^ 2) * (mgDual x j - mgDual x' j) ^ 2 +
                ((p j * p j ^ 2)⁻¹ * ρ j ^ 2) *
                  GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2 by ring, hcoef j]
        _ ≤ S ^ 4 * (mgDual x j - mgDual x' j) ^ 2 +
              p j * S ^ 4 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2 := by
            gcongr; nlinarith [hp1, pow_nonneg hS_nn 4]
    calc ∑ j : Fin n, (p j * p j ^ 2)⁻¹ * mgDualNorm (mgDecompN A j x - mgDecompN A j x') ^ 2
      _ ≤ ∑ j : Fin n, (S ^ 4 * (mgDual x j - mgDual x' j) ^ 2 +
            p j * S ^ 4 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ h1 j
      _ = S ^ 4 * (∑ j : Fin n, (mgDual x j - mgDual x' j) ^ 2) +
            (∑ j : Fin n, p j) *
              (S ^ 4 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ S ^ 4 * GameTheory.l1NormVec (mgDual x - mgDual x') ^ 2 +
            1 * (S ^ 4 * GameTheory.l1NormVec (mgPrimal x - mgPrimal x') ^ 2) := by
          gcongr
          simpa only [sq_l2NormVec, Pi.sub_apply] using pow_le_pow_left₀
            (l2NormVec_nonneg _) (l2NormVec_le_l1NormVec (mgDual x - mgDual x')) 2
      _ = lhalfNormVec ρ ^ 2 * mgPrimalNorm (x - x') ^ 2 := by
          rw [hlhalf_eq, mgPrimalNorm_apply, Real.sq_sqrt (by positivity), mgPrimal_sub,
            mgDual_sub]; ring
  exact ⟨hbound, (bddAbove_lpqRatioSet_of_isLpqBound hbound).2⟩

end MatrixGames

end Papers.arxiv_2411_00979
