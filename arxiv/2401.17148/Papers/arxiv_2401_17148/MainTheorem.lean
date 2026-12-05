module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2401_17148.SectionalCurvature

import PaperLib.Probability.MarkovChain.RelaxationTime
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Entropic Contraction from Non-Negative Sectional Curvature

Formalization of the main theorem and its immediate consequences from Caputo, Münch, and Salez,
*Entropy and curvature: beyond the Peres-Tetali conjecture* (`arXiv:2401.17148`), Sections 1–2:

1. **Entropic contraction constant**: `entropicRatio` ($\mathcal{H}(\mu)$), `entropicContraction`
   ($\alpha(P)$), nonnegativity, upper bound $1$, continuity away from $\pi$, and optimality.
2. **Optimizer equation**: `logEReal` and `optimizer_logEReal_eq`, establishing
   $(P \log P^\star f)(x) = (1 - \alpha) \log f(x)$ in $\mathbb{R} \cup \{-\infty\}$ for any
   maximizer $\mu \ne \pi$ of $\mathcal{H}$, including the degenerate cases $\mu(x) = 0$ and
   $1 - \alpha = 0$.
3. **Linearization near equilibrium**: `limsup_entropicRatio_le`, bounding
   $\limsup_{n \to \infty} \mathcal{H}(\mu_n) \le 1 - \kappa(P P^\star)$ via the second-order
   Taylor expansion of `InformationTheory.klFun` and the spectral decomposition of $P P^\star$.
4. **Main theorem and universal corollaries**: `hasEntropicContraction_of_hasGeometricContraction`,
   `ollivierCurvature_le_entropicContraction`, `hasEntropicContraction_of_isIrreducible`,
   `hasEntropicContraction_exp_smul`, time-varying and uniform MLSI bounds
   `hasEntropicContraction_exp_smul_sub_one` and `relEntropy_exp_smul_sub_one_le_exp`, and the
   total-variation entropy dissipation bound `relEntropy_vecMul_exp_smul_le_maxRowTvDist` via
   `maxRowTvDist`.

## Main declarations

* `Papers.arxiv_2401_17148.entropicRatio`, `Papers.arxiv_2401_17148.entropicContraction`,
  `Papers.arxiv_2401_17148.hasEntropicContraction_entropicContraction`,
  `Papers.arxiv_2401_17148.hasEntropicContraction_iff_le_entropicContraction`.
* `Papers.arxiv_2401_17148.logEReal`, `Papers.arxiv_2401_17148.optimizer_logEReal_eq`.
* `Papers.arxiv_2401_17148.limsup_entropicRatio_le`.
* `Papers.arxiv_2401_17148.hasEntropicContraction_of_hasGeometricContraction`,
  `Papers.arxiv_2401_17148.ollivierCurvature_le_entropicContraction`,
  `Papers.arxiv_2401_17148.hasEntropicContraction_of_isIrreducible`,
  `Papers.arxiv_2401_17148.hasEntropicContraction_exp_smul`,
  `Papers.arxiv_2401_17148.hasEntropicContraction_exp_smul_sub_one`,
  `Papers.arxiv_2401_17148.relEntropy_exp_smul_sub_one_le_exp`.
* `Papers.arxiv_2401_17148.maxRowTvDist`,
  `Papers.arxiv_2401_17148.relEntropy_vecMul_le_maxRowTvDist`,
  `Papers.arxiv_2401_17148.relEntropy_vecMul_exp_smul_le_maxRowTvDist`.

## Source correspondence

* Section 1 (`sec:intro`):
  * Main theorem (`th:main`): `hasEntropicContraction_of_hasGeometricContraction`,
    `ollivierCurvature_le_entropicContraction`, `hasEntropicContraction_of_isIrreducible`,
    `hasEntropicContraction_exp_smul`.
  * Eq. (`timevarying`): `hasEntropicContraction_exp_smul_sub_one`.
  * Eq. (`MLSI`): `relEntropy_exp_smul_sub_one_le_exp`.
  * Corollary 1 (`cor:dbarcor`): `maxRowTvDist`, `relEntropy_vecMul_le_maxRowTvDist`,
    `relEntropy_vecMul_exp_smul_le_maxRowTvDist`.
* Section 2:
  * Eq. (`def:alpha`): `entropicRatio`, `entropicContraction`.
  * Lemma 2 (`lm:optimizer`): `logEReal`, `optimizer_logEReal_eq`.
  * Lemma 3 (`lm:linear`): `limsup_entropicRatio_le`.

## Formalization Notes

None for the main theorem, optimizer lemma, linearization lemma, or total-variation corollary.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### 1. Entropic contraction ratio and optimal constant -/

section EntropicContraction

variable {X : Type*}

/-- Entropic contraction ratio $\mathcal{H}(\mu) = H(\mu P \mid \pi) / H(\mu \mid \pi)$
for a finite stochastic matrix $P$, reference law $\pi$, and input law $\mu$. -/
noncomputable def entropicRatio [Fintype X] (P : Matrix X X ℝ) (π μ : X → ℝ) : ℝ :=
  relEntropy (μ ᵥ* P) π / relEntropy μ π

/-- Definitional unfolding of `entropicRatio` as a function of $\mu$. -/
lemma entropicRatio_def [Fintype X] (P : Matrix X X ℝ) (π : X → ℝ) :
    entropicRatio P π = fun μ ↦ relEntropy (μ ᵥ* P) π / relEntropy μ π :=
  rfl

/-- Pointwise evaluation of `entropicRatio`. -/
lemma entropicRatio_apply [Fintype X] (P : Matrix X X ℝ) (π μ : X → ℝ) :
    entropicRatio P π μ = relEntropy (μ ᵥ* P) π / relEntropy μ π :=
  rfl

/-- Nonnegativity of `entropicRatio` when $P$ is row-stochastic and $\pi > 0$. -/
lemma entropicRatio_nonneg [Fintype X] {P : Matrix X X ℝ} {π μ : X → ℝ}
    (hP : IsStochasticMatrix P) (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) :
    0 ≤ entropicRatio P π μ :=
  div_nonneg (relEntropy_nonneg (hP.vecMul_isProbDist hμ) hπ hπ_pos)
    (relEntropy_nonneg hμ hπ hπ_pos)

/-- Every row-stochastic matrix with stationary distribution $\pi > 0$ has
`entropicRatio P π μ ≤ 1`. -/
lemma entropicRatio_le_one [Fintype X] {P : Matrix X X ℝ} {π μ : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hμ : IsProbDist μ)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    entropicRatio P π μ ≤ 1 := by
  rw [entropicRatio_apply]
  rcases eq_or_lt_of_le (relEntropy_nonneg hμ hπ hπ_pos) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (relEntropy_vecMul_le hP hstat hμ hπ hπ_pos)

private lemma continuous_vecMul_matrix [Fintype X] (P : Matrix X X ℝ) :
    Continuous (fun μ : X → ℝ ↦ μ ᵥ* P) := by
  refine continuous_pi fun y ↦ ?_
  change Continuous fun μ : X → ℝ ↦ ∑ x : X, μ x * P x y
  exact continuous_finsetSum Finset.univ fun x _ ↦ (continuous_apply x).mul continuous_const

/-- Continuity of `entropicRatio P π` at any $\mu$ with $H(\mu \mid \pi) \ne 0$ when $\pi$
vanishes nowhere. -/
lemma continuousAt_entropicRatio [Fintype X] {P : Matrix X X ℝ} {π μ : X → ℝ}
    (hπ : ∀ x, π x ≠ 0) (hne : relEntropy μ π ≠ 0) :
    ContinuousAt (entropicRatio P π) μ := by
  have hnum : ContinuousAt (fun ν : X → ℝ ↦ relEntropy (ν ᵥ* P) π) μ :=
    ((continuous_relEntropy hπ).comp (continuous_vecMul_matrix P)).continuousAt
  have hden : ContinuousAt (fun ν : X → ℝ ↦ relEntropy ν π) μ :=
    (continuous_relEntropy hπ).continuousAt
  exact hnum.div hden hne

/-- Continuity of `entropicRatio P π` on the probability simplex away from $\pi$. -/
theorem continuousOn_entropicRatio [Fintype X] (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    ContinuousOn (entropicRatio P π) {μ : X → ℝ | IsProbDist μ ∧ μ ≠ π} := by
  intro μ hμ
  have hne : relEntropy μ π ≠ 0 := (relEntropy_pos_of_ne hμ.1 hπ hπ_pos hμ.2).ne'
  exact (continuousAt_entropicRatio (fun x ↦ (hπ_pos x).ne') hne).continuousWithinAt

/-- Optimal entropic contraction constant $\alpha(P) = 1 - \sup_{\mu \ne \pi} \mathcal{H}(\mu)$
relative to $\pi$. -/
noncomputable def entropicContraction [Fintype X] (P : Matrix X X ℝ) (π : X → ℝ) : ℝ :=
  1 - sSup {r : ℝ | ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π ∧ r = entropicRatio P π μ}

/-- Definitional unfolding of `entropicContraction`. -/
lemma entropicContraction_def [Fintype X] (P : Matrix X X ℝ) (π : X → ℝ) :
    entropicContraction P π =
      1 - sSup {r : ℝ | ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π ∧ r = entropicRatio P π μ} :=
  rfl

private lemma bddAbove_entropicRatio_set [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) :
    BddAbove {r : ℝ | ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π ∧ r = entropicRatio P π μ} :=
  ⟨1, fun _ ⟨_, hμ, _, hr⟩ ↦ hr ▸ entropicRatio_le_one hP hstat hμ hπ hπ_pos⟩

private lemma exists_probDist_ne [Fintype X] [Nontrivial X] (π : X → ℝ) :
    ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  by_cases hx : diracDist x = π
  · refine ⟨diracDist y, isProbDist_diracDist y, fun hy ↦ hxy ?_⟩
    have h0 := congrFun (hx.trans hy.symm) x
    simpa [diracDist_apply] using h0
  · exact ⟨diracDist x, isProbDist_diracDist x, hx⟩

private lemma entropicRatio_set_nonempty [Fintype X] [Nontrivial X] (P : Matrix X X ℝ)
    (π : X → ℝ) :
    {r : ℝ | ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π ∧ r = entropicRatio P π μ}.Nonempty :=
  let ⟨μ, hμ, hne⟩ := exists_probDist_ne π
  ⟨entropicRatio P π μ, μ, hμ, hne, rfl⟩

/-- Nonnegativity of `entropicContraction P π` under row-stochasticity and $\pi > 0$. -/
lemma entropicContraction_nonneg [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) :
    0 ≤ entropicContraction P π := by
  rw [entropicContraction_def]
  have hle : sSup {r : ℝ | ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π ∧ r = entropicRatio P π μ} ≤ 1 :=
    Real.sSup_le (fun _ ⟨μ, hμ, _, hr⟩ ↦ hr ▸ entropicRatio_le_one hP hstat hμ hπ hπ_pos)
      zero_le_one
  linarith

/-- Upper bound `entropicContraction P π ≤ 1` under row-stochasticity and $\pi > 0$. -/
lemma entropicContraction_le_one [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    entropicContraction P π ≤ 1 := by
  rw [entropicContraction_def]
  have hnn : 0 ≤ sSup {r : ℝ | ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π ∧ r = entropicRatio P π μ} :=
    Real.sSup_nonneg fun _ ⟨μ, hμ, _, hr⟩ ↦ hr ▸ entropicRatio_nonneg hP hμ hπ hπ_pos
  linarith

/-- Every row-stochastic matrix with stationary distribution $\pi > 0$ satisfies entropic
contraction at rate `entropicContraction P π`. -/
theorem hasEntropicContraction_entropicContraction [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) :
    HasEntropicContraction P π (entropicContraction P π) := by
  intro μ hμ
  by_cases hμ_eq : μ = π
  · rw [hμ_eq, (isStationaryMeasure_iff P π).mp hstat, relEntropy_self, mul_zero]
  · have hH_pos : 0 < relEntropy μ π := relEntropy_pos_of_ne hμ hπ hπ_pos hμ_eq
    have hmem : entropicRatio P π μ ∈
        {r : ℝ | ∃ ν : X → ℝ, IsProbDist ν ∧ ν ≠ π ∧ r = entropicRatio P π ν} :=
      ⟨μ, hμ, hμ_eq, rfl⟩
    have hle : entropicRatio P π μ ≤ 1 - entropicContraction P π := by
      rw [entropicContraction_def, sub_sub_cancel]
      exact le_csSup (bddAbove_entropicRatio_set hP hstat hπ hπ_pos) hmem
    rwa [entropicRatio_apply, div_le_iff₀ hH_pos] at hle

/-- Optimality of `entropicContraction P π`: on a nontrivial finite state space,
`HasEntropicContraction P π κ` holds if and only if `κ ≤ entropicContraction P π`. -/
theorem hasEntropicContraction_iff_le_entropicContraction [Fintype X] [Nontrivial X]
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (κ : ℝ) :
    HasEntropicContraction P π κ ↔ κ ≤ entropicContraction P π := by
  constructor
  · intro hEC
    have hsle : sSup {r : ℝ | ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π ∧ r = entropicRatio P π μ} ≤
        1 - κ := by
      refine csSup_le (entropicRatio_set_nonempty P π) ?_
      rintro r ⟨μ, hμ, hμ_ne, rfl⟩
      rw [entropicRatio_apply, div_le_iff₀ (relEntropy_pos_of_ne hμ hπ hπ_pos hμ_ne)]
      exact hEC μ hμ
    rw [entropicContraction_def]
    linarith
  · intro hle μ hμ
    have h1 := hasEntropicContraction_entropicContraction hP hstat hπ hπ_pos μ hμ
    have h2 : (1 - entropicContraction P π) * relEntropy μ π ≤ (1 - κ) * relEntropy μ π :=
      mul_le_mul_of_nonneg_right (by linarith) (relEntropy_nonneg hμ hπ hπ_pos)
    exact h1.trans h2

end EntropicContraction

/-! ### 2. Extended logarithm and the optimizer equation -/

section OptimizerEquation

variable {X : Type*}

/-- Extended-real logarithm $\log : \mathbb{R} \to \mathbb{R} \cup \{-\infty, +\infty\}$ taking
value `⊥` on $(-\infty, 0]$. -/
noncomputable def logEReal (r : ℝ) : EReal :=
  if 0 < r then (Real.log r : EReal) else ⊥

/-- Definitional unfolding of `logEReal`. -/
lemma logEReal_def (r : ℝ) :
    logEReal r = if 0 < r then (Real.log r : EReal) else ⊥ :=
  rfl

/-- Evaluation of `logEReal` at a strictly positive real number. -/
@[simp, grind =]
lemma logEReal_of_pos {r : ℝ} (hr : 0 < r) : logEReal r = (Real.log r : EReal) :=
  ite_eq_left hr

/-- Evaluation of `logEReal` at a nonpositive real number. -/
@[simp, grind =]
lemma logEReal_of_nonpos {r : ℝ} (hr : r ≤ 0) : logEReal r = ⊥ :=
  ite_eq_right (not_lt.mpr hr)

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ((∑ i ∈ s, c i : ℝ) : EReal) = ∑ i ∈ s, (c i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma sum_mul_logEReal_eq_coe_of_pos [Fintype X] {a b : X → ℝ}
    (hb : ∀ y, a y = 0 ∨ 0 < b y) :
    ∑ y : X, (a y : EReal) * logEReal (b y) = ((∑ y : X, a y * Real.log (b y) : ℝ) : EReal) := by
  rw [coe_sum_ereal]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases hb y with hy0 | hypos
  · simp [hy0]
  · rw [logEReal_of_pos hypos, ← EReal.coe_mul]

private lemma sum_mul_logEReal_eq_bot_of_exists [Fintype X] (a b : X → ℝ)
    (y₀ : X) (hy₀ : 0 < a y₀) (hb₀ : b y₀ ≤ 0) :
    ∑ y : X, (a y : EReal) * logEReal (b y) = ⊥ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun y ↦ (a y : EReal) * logEReal (b y))
    (Finset.mem_univ y₀)]
  rw [logEReal_of_nonpos hb₀, EReal.coe_mul_bot_of_pos hy₀, EReal.bot_add]

private lemma adjointMatrix_mulVec_div [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hπ : ∀ x, π x ≠ 0) (μ : X → ℝ) (y : X) :
    (adjointMatrix P π *ᵥ (fun z ↦ μ z / π z)) y = (μ ᵥ* P) y / π y := by
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct]
  rw [eq_div_iff (hπ y), Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 := mul_adjointMatrix_apply (P := P) (hπ y) z
  calc
    adjointMatrix P π y z * (μ z / π z) * π y
        = (μ z / π z) * (π y * adjointMatrix P π y z) := by ring
    _ = (μ z / π z) * (π z * P z y) := by rw [h1]
    _ = μ z * P z y := by field_simp [hπ z]

private noncomputable def mixDist (ν w : X → ℝ) (θ : ℝ) : X → ℝ :=
  (1 + θ)⁻¹ • (ν + θ • w)

private lemma mixDist_apply (ν w : X → ℝ) (θ : ℝ) (z : X) :
    mixDist ν w θ z = (1 + θ)⁻¹ * (ν z + θ * w z) :=
  rfl

private lemma mixDist_zero (ν w : X → ℝ) : mixDist ν w 0 = ν := by
  ext z; simp [mixDist_apply]

private lemma isProbDist_mixDist [Fintype X] {ν w : X → ℝ} (hν : IsProbDist ν)
    (hw : IsProbDist w) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsProbDist (mixDist ν w θ) := by
  have h1θ : 0 < 1 + θ := by linarith
  refine ⟨fun z ↦ mul_nonneg (inv_nonneg.mpr h1θ.le)
    (add_nonneg (hν.nonneg z) (mul_nonneg hθ (hw.nonneg z))), ?_⟩
  simp only [mixDist_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hν.sum_eq_one,
    hw.sum_eq_one]
  field_simp [h1θ.ne']

private lemma isProbDist_mixDist_dirac [Fintype X] [DecidableEq X] {μ : X → ℝ} (hμ : IsProbDist μ)
    (x : X) {θ : ℝ} (hθ1 : -1 < θ) (hθx : -μ x ≤ θ) :
    IsProbDist (mixDist μ (diracDist x) θ) := by
  have h1θ : 0 < 1 + θ := by linarith
  refine ⟨fun z ↦ mul_nonneg (inv_nonneg.mpr h1θ.le) ?_, ?_⟩
  · rw [show (μ + θ • diracDist x) z = μ z + θ * diracDist x z from rfl, diracDist_apply]
    by_cases hzx : z = x
    · subst hzx; simp; linarith
    · simp [hzx, hμ.nonneg z]
  · simp only [mixDist_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hμ.sum_eq_one,
      (isProbDist_diracDist x).sum_eq_one]
    field_simp [h1θ.ne']

private lemma mixDist_dirac_vecMul [Fintype X] [DecidableEq X] (μ : X → ℝ) (P : Matrix X X ℝ)
    (x : X) (θ : ℝ) :
    mixDist μ (diracDist x) θ ᵥ* P = mixDist (μ ᵥ* P) (P x) θ := by
  simp only [mixDist, Matrix.smul_vecMul, Matrix.add_vecMul, diracDist_vecMul]

private lemma hasDerivAt_mixDist_apply (ν w : X → ℝ) (z : X) :
    HasDerivAt (fun θ ↦ mixDist ν w θ z) (w z - ν z) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ ↦ 1 + θ) 1 0 := (hasDerivAt_id' 0).const_add 1
  have hinv : HasDerivAt (fun θ : ℝ ↦ (1 + θ)⁻¹) (-1) 0 := by
    simpa [Function.comp_def] using
      (hasDerivAt_inv (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp 0 h1
  have hlin : HasDerivAt (fun θ ↦ ν z + θ * w z) (w z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (w z)).const_add (ν z)
  exact (hinv.mul hlin).congr_deriv (by simp; ring)

private lemma continuousAt_mixDist (ν w : X → ℝ) :
    ContinuousAt (fun θ : ℝ ↦ mixDist ν w θ) 0 :=
  continuousAt_pi.mpr fun z ↦ (hasDerivAt_mixDist_apply ν w z).continuousAt

private lemma hasDerivAt_mul_log_div {c : ℝ} (hc : 0 < c) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    HasDerivAt (fun u : ℝ ↦ u * Real.log (u / c)) (Real.log (u₀ / c) + 1) u₀ := by
  have heq : (fun u : ℝ ↦ u * Real.log (u / c)) =ᶠ[𝓝 u₀]
      fun u : ℝ ↦ u * Real.log u - u * Real.log c :=
    (eventually_ne_nhds hu₀.ne').mono fun u hu ↦ by
      dsimp only
      rw [Real.log_div hu hc.ne']
      ring
  have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log c) (Real.log c) u₀ := by
    simpa using (hasDerivAt_id' u₀).mul_const (Real.log c)
  have hd : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u * Real.log c)
      (Real.log u₀ + 1 - Real.log c) u₀ :=
    (Real.hasDerivAt_mul_log hu₀.ne').sub hmul
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Real.log_div hu₀.ne' hc.ne']
  ring

private lemma hasDerivAt_relEntropy_mixDist_term {ν w π : X → ℝ} (hν : ∀ z, 0 ≤ ν z)
    (hπ : ∀ z, 0 < π z) (z : X) (hz : ν z = 0 → w z = 0) :
    HasDerivAt (fun θ ↦ mixDist ν w θ z * Real.log (mixDist ν w θ z / π z))
      (w z * Real.log (ν z / π z) - ν z * Real.log (ν z / π z) + (w z - ν z)) 0 := by
  by_cases h0 : ν z = 0
  · have hw0 : w z = 0 := hz h0
    have hfun : (fun θ ↦ mixDist ν w θ z * Real.log (mixDist ν w θ z / π z)) = fun _ ↦ 0 := by
      funext θ; simp [mixDist_apply, h0, hw0]
    rw [hfun, h0, hw0]
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have hpos : 0 < ν z := lt_of_le_of_ne (hν z) (Ne.symm h0)
    have hmix0 : mixDist ν w 0 z = ν z := by simp [mixDist_apply]
    have houter : HasDerivAt (fun u : ℝ ↦ u * Real.log (u / π z))
        (Real.log (ν z / π z) + 1) (mixDist ν w 0 z) := by
      rw [hmix0]
      exact hasDerivAt_mul_log_div (hπ z) hpos
    refine (houter.comp 0 (hasDerivAt_mixDist_apply ν w z)).congr_deriv ?_
    simp only [div_eq_mul_inv]
    ring

private lemma hasDerivAt_relEntropy_mixDist [Fintype X] {ν w π : X → ℝ} (hν : IsProbDist ν)
    (hw : IsProbDist w) (hπ : ∀ z, 0 < π z) (hsupp : ∀ z, ν z = 0 → w z = 0) :
    HasDerivAt (fun θ ↦ relEntropy (mixDist ν w θ) π)
      (∑ z : X, w z * Real.log (ν z / π z) - relEntropy ν π) 0 := by
  let f : X → ℝ → ℝ := fun z θ ↦ mixDist ν w θ z * Real.log (mixDist ν w θ z / π z)
  have hf : ∀ z ∈ Finset.univ, HasDerivAt (f z)
      (w z * Real.log (ν z / π z) - ν z * Real.log (ν z / π z) + (w z - ν z)) 0 :=
    fun z _ ↦ hasDerivAt_relEntropy_mixDist_term hν.nonneg hπ z (hsupp z)
  have hsum : HasDerivAt (fun θ ↦ ∑ z : X, f z θ)
      (∑ z : X, (w z * Real.log (ν z / π z) - ν z * Real.log (ν z / π z) + (w z - ν z))) 0 :=
    (HasDerivAt.sum hf).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦ (Finset.sum_apply θ Finset.univ f).symm)
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hw.sum_eq_one, hν.sum_eq_one,
    sub_self, add_zero, relEntropy_def]

private lemma tendsto_finset_sum_atBot {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (F : Filter ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) F atBot) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F atBot := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s' _ _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s')).atBot_add_atBot
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma tendsto_relEntropy_mixDist_sub_div_atBot [Fintype X] {ν w π : X → ℝ}
    (hν : IsProbDist ν) (hw : IsProbDist w) (hπ : ∀ z, 0 < π z)
    (hz₀ : ∃ z₀ : X, ν z₀ = 0 ∧ 0 < w z₀) :
    Tendsto (fun θ : ℝ ↦ (relEntropy (mixDist ν w θ) π - relEntropy ν π) / θ)
      (𝓝[>] 0) atBot := by
  classical
  let sBot : Finset X := Finset.univ.filter fun z ↦ ν z = 0 ∧ 0 < w z
  let sFin : Finset X := sBotᶜ
  have hsBot_ne : sBot.Nonempty := by
    obtain ⟨z₀, hz1, hz2⟩ := hz₀
    exact ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz1, hz2⟩⟩
  let q : X → ℝ → ℝ := fun z θ ↦
    (mixDist ν w θ z * Real.log (mixDist ν w θ z / π z) - ν z * Real.log (ν z / π z)) / θ
  have hterm_bot : ∀ z ∈ sBot, Tendsto (q z) (𝓝[>] 0) atBot := by
    intro z hz
    obtain ⟨hz0, hwpos⟩ := (Finset.mem_filter.mp hz).2
    have hcoeff : Tendsto (fun θ : ℝ ↦ (1 + θ)⁻¹ * w z) (𝓝[>] 0) (𝓝 (w z)) := by
      have h0 : ContinuousAt (fun θ : ℝ ↦ (1 + θ)⁻¹ * w z) 0 :=
        ((continuousAt_id.const_add 1).inv₀ (by norm_num)).mul continuousAt_const
      simpa using h0.continuousWithinAt.tendsto
    have harg : Tendsto (fun θ : ℝ ↦ (1 + θ)⁻¹ * θ * w z / π z) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : ContinuousAt (fun θ : ℝ ↦ (1 + θ)⁻¹ * θ * w z / π z) 0 :=
          ((((continuousAt_id.const_add 1).inv₀ (by norm_num)).mul continuousAt_id).mul
            continuousAt_const).div_const (π z)
        simpa using h0.continuousWithinAt.tendsto
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        have hθ_pos : 0 < θ := hθ
        have h1θ : 0 < 1 + θ := by linarith
        exact div_pos (mul_pos (mul_pos (inv_pos.mpr h1θ) hθ_pos) hwpos) (hπ z)
    have hlog : Tendsto (fun θ ↦ Real.log ((1 + θ)⁻¹ * θ * w z / π z)) (𝓝[>] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp harg
    have hprod : Tendsto (fun θ ↦ (1 + θ)⁻¹ * w z *
        Real.log ((1 + θ)⁻¹ * θ * w z / π z)) (𝓝[>] 0) atBot := by
      have hhalf : ∀ᶠ θ : ℝ in 𝓝[>] 0, w z / 2 ≤ (1 + θ)⁻¹ * w z ∧
          Real.log ((1 + θ)⁻¹ * θ * w z / π z) ≤ 0 :=
        (hcoeff.eventually (Ici_mem_nhds (by linarith : w z / 2 < w z))).and
          (hlog.eventually (eventually_le_atBot 0))
      refine tendsto_atBot_mono' _ ?_ (hlog.const_mul_atBot (half_pos hwpos))
      filter_upwards [hhalf] with θ ⟨h1, h2⟩
      exact mul_le_mul_of_nonpos_right h1 h2
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    simp only [q, mixDist_apply, hz0, zero_add, zero_mul, sub_zero]
    rw [show (1 + θ)⁻¹ * (θ * w z) / π z = (1 + θ)⁻¹ * θ * w z / π z by ring]
    field_simp [hθ_ne]
  have hterm_fin : ∀ z : X, ∃ L : ℝ, z ∈ sFin → Tendsto (q z) (𝓝[>] 0) (𝓝 L) := by
    intro z
    by_cases hz : z ∈ sFin
    · have hnot : ¬ (ν z = 0 ∧ 0 < w z) := by simpa [sFin, sBot] using hz
      have hsupp : ν z = 0 → w z = 0 := fun hz0 ↦
        le_antisymm (not_lt.mp fun hgt ↦ hnot ⟨hz0, hgt⟩) (hw.nonneg z)
      have hd := hasDerivAt_relEntropy_mixDist_term hν.nonneg hπ z hsupp
      refine ⟨w z * Real.log (ν z / π z) - ν z * Real.log (ν z / π z) + (w z - ν z), fun _ ↦ ?_⟩
      simpa [q, mixDist_zero, slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose L hL using hterm_fin
  have hsum_fin : Tendsto (fun θ ↦ ∑ z ∈ sFin, q z θ) (𝓝[>] 0) (𝓝 (∑ z ∈ sFin, L z)) :=
    tendsto_finsetSum sFin fun z hz ↦ hL z hz
  have hsum_bot : Tendsto (fun θ ↦ ∑ z ∈ sBot, q z θ) (𝓝[>] 0) atBot :=
    tendsto_finset_sum_atBot sBot hsBot_ne (𝓝[>] 0) q hterm_bot
  have htot : Tendsto (fun θ ↦ ∑ z : X, q z θ) (𝓝[>] 0) atBot := by
    have hsplit : (fun θ ↦ ∑ z : X, q z θ) =
        fun θ ↦ (∑ z ∈ sBot, q z θ) + ∑ z ∈ sFin, q z θ := by
      funext θ
      exact (Finset.sum_add_sum_compl sBot (fun z ↦ q z θ)).symm
    rw [hsplit]
    exact hsum_bot.atBot_add hsum_fin
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ _
  simp only [q, relEntropy_def, ← Finset.sum_sub_distrib, ← Finset.sum_div]

private lemma vecMul_eq_stationary_of_entropicRatio_eq_zero [Fintype X] {P : Matrix X X ℝ}
    {π μ : X → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hmax : ∀ ν : X → ℝ, IsProbDist ν → ν ≠ π → entropicRatio P π ν ≤ entropicRatio P π μ)
    (hzero : entropicRatio P π μ = 0) (ν : X → ℝ) (hν : IsProbDist ν) :
    ν ᵥ* P = π := by
  by_cases hν_eq : ν = π
  · exact hν_eq ▸ (isStationaryMeasure_iff P π).mp hstat
  · have h0 : entropicRatio P π ν = 0 :=
      le_antisymm ((hmax ν hν hν_eq).trans_eq hzero) (entropicRatio_nonneg hP hν hπ hπ_pos)
    have hH_pos : 0 < relEntropy ν π := relEntropy_pos_of_ne hν hπ hπ_pos hν_eq
    rw [entropicRatio_apply, div_eq_zero_iff, or_iff_left hH_pos.ne'] at h0
    exact (relEntropy_eq_zero_iff (hP.vecMul_isProbDist hν) hπ hπ_pos).mp h0

/-- Optimizer equation: any maximizer $\mu \ne \pi$ of `entropicRatio P π` satisfies
$\sum_y P(x, y) \logEReal((P^\star (\mu / \pi))(y)) = (1 - \alpha) \logEReal(\mu(x) / \pi(x))$
in `EReal` for every $x \in X$. -/
theorem optimizer_logEReal_eq [Fintype X] {P : Matrix X X ℝ} {π μ : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (hμ : IsProbDist μ) (hμ_ne : μ ≠ π)
    (hmax : ∀ ν : X → ℝ, IsProbDist ν → ν ≠ π →
      entropicRatio P π ν ≤ entropicRatio P π μ) (x : X) :
    ∑ y : X, (P x y : EReal) * logEReal ((adjointMatrix P π *ᵥ (fun z ↦ μ z / π z)) y) =
      ((entropicRatio P π μ : ℝ) : EReal) * logEReal (μ x / π x) := by
  classical
  have hπ_ne : ∀ z, π z ≠ 0 := fun z ↦ (hπ_pos z).ne'
  have h_adj (y : X) :
      (adjointMatrix P π *ᵥ (fun z ↦ μ z / π z)) y = (μ ᵥ* P) y / π y :=
    adjointMatrix_mulVec_div hπ_ne μ y
  simp_rw [h_adj]
  have hμP : IsProbDist (μ ᵥ* P) := hP.vecMul_isProbDist hμ
  have h_nn : 0 ≤ entropicRatio P π μ := entropicRatio_nonneg hP hμ hπ hπ_pos
  rcases h_nn.eq_or_lt with hzero | hr_pos
  · have hzero' : entropicRatio P π μ = 0 := hzero.symm
    have hμP_eq : μ ᵥ* P = π :=
      vecMul_eq_stationary_of_entropicRatio_eq_zero hP hstat hπ hπ_pos hmax hzero' μ hμ
    have hsum : ∀ y : X, (P x y : EReal) * logEReal ((μ ᵥ* P) y / π y) = 0 := fun y ↦ by
      rw [hμP_eq, div_self (hπ_ne y), logEReal_of_pos zero_lt_one, Real.log_one, EReal.coe_zero,
        mul_zero]
    simp [hzero', hsum]
  · have hH_pos : 0 < relEntropy μ π := relEntropy_pos_of_ne hμ hπ hπ_pos hμ_ne
    have hmix_ne : ∀ᶠ θ : ℝ in 𝓝 0, mixDist μ (diracDist x) θ ≠ π :=
      (continuousAt_mixDist μ (diracDist x)).eventually_ne (by simpa [mixDist_zero] using hμ_ne)
    by_cases hμx : μ x = 0
    · have hRHS : ((entropicRatio P π μ : ℝ) : EReal) * logEReal (μ x / π x) = ⊥ := by
        rw [hμx, zero_div, logEReal_of_nonpos le_rfl, EReal.coe_mul_bot_of_pos hr_pos]
      rw [hRHS]
      by_contra hLHS_ne_bot
      have hsupp : ∀ y : X, (μ ᵥ* P) y = 0 → P x y = 0 := fun y hy0 ↦ by
        by_contra hPxy
        have hPxy_pos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy)
        exact hLHS_ne_bot (sum_mul_logEReal_eq_bot_of_exists (P x) (fun z ↦ (μ ᵥ* P) z / π z)
          y hPxy_pos (by rw [hy0, zero_div]))
      have hN_deriv := hasDerivAt_relEntropy_mixDist hμP (isProbDist_row hP x) hπ_pos hsupp
      have hN_slope : Tendsto (fun θ : ℝ ↦
          (relEntropy (mixDist (μ ᵥ* P) (P x) θ) π - relEntropy (μ ᵥ* P) π) / θ)
          (𝓝[>] 0) (𝓝 (∑ y : X, P x y * Real.log ((μ ᵥ* P) y / π y) - relEntropy (μ ᵥ* P) π)) :=
        by simpa [mixDist_zero, slope_def_field, div_eq_inv_mul] using
          hN_deriv.tendsto_slope_zero_right
      have hD_bot := tendsto_relEntropy_mixDist_sub_div_atBot hμ (isProbDist_diracDist x) hπ_pos
        ⟨x, hμx, by simp⟩
      have hD_cont : Tendsto (fun θ : ℝ ↦ relEntropy (mixDist μ (diracDist x) θ) π)
          (𝓝[>] 0) (𝓝 (relEntropy μ π)) := by
        have hc : ContinuousAt (fun θ : ℝ ↦ relEntropy (mixDist μ (diracDist x) θ) π) 0 :=
          (continuous_relEntropy hπ_ne).continuousAt.comp (continuousAt_mixDist μ (diracDist x))
        simpa [mixDist_zero] using hc.continuousWithinAt.tendsto
      have hnum_atTop : Tendsto (fun θ : ℝ ↦
          (relEntropy (mixDist (μ ᵥ* P) (P x) θ) π - relEntropy (μ ᵥ* P) π) / θ -
          entropicRatio P π μ *
            ((relEntropy (mixDist μ (diracDist x) θ) π - relEntropy μ π) / θ))
          (𝓝[>] 0) atTop := by
        have hneg : Tendsto (fun θ : ℝ ↦ -(entropicRatio P π μ *
            ((relEntropy (mixDist μ (diracDist x) θ) π - relEntropy μ π) / θ)))
            (𝓝[>] 0) atTop :=
          tendsto_neg_atBot_atTop.comp (hD_bot.const_mul_atBot hr_pos)
        simpa [sub_eq_add_neg] using hN_slope.add_atTop hneg
      have hquot_atTop : Tendsto (fun θ : ℝ ↦
          (entropicRatio P π (mixDist μ (diracDist x) θ) - entropicRatio P π μ) / θ)
          (𝓝[>] 0) atTop := by
        have hdiv : Tendsto (fun θ : ℝ ↦
            ((relEntropy (mixDist (μ ᵥ* P) (P x) θ) π - relEntropy (μ ᵥ* P) π) / θ -
            entropicRatio P π μ *
              ((relEntropy (mixDist μ (diracDist x) θ) π - relEntropy μ π) / θ)) /
              relEntropy (mixDist μ (diracDist x) θ) π) (𝓝[>] 0) atTop := by
          have hbound : ∀ᶠ θ : ℝ in 𝓝[>] 0,
              0 ≤ (relEntropy (mixDist (μ ᵥ* P) (P x) θ) π - relEntropy (μ ᵥ* P) π) / θ -
                entropicRatio P π μ *
                  ((relEntropy (mixDist μ (diracDist x) θ) π - relEntropy μ π) / θ) ∧
              0 < relEntropy (mixDist μ (diracDist x) θ) π ∧
              relEntropy (mixDist μ (diracDist x) θ) π ≤ 2 * relEntropy μ π :=
            (hnum_atTop.eventually (eventually_ge_atTop 0)).and
              ((hD_cont.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun θ hθ ↦
                ⟨hθ.1, hθ.2.le⟩)
          refine tendsto_atTop_mono' _ ?_
            (hnum_atTop.atTop_div_const (by positivity : 0 < 2 * relEntropy μ π))
          filter_upwards [hbound] with θ ⟨h1, h2, h3⟩
          exact div_le_div_of_nonneg_left h1 h2 h3
        refine hdiv.congr' ?_
        have hD_pos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < relEntropy (mixDist μ (diracDist x) θ) π :=
          hD_cont.eventually (Ioi_mem_nhds hH_pos)
        filter_upwards [self_mem_nhdsWithin, hD_pos] with θ hθ hDθ
        have hθ_ne : θ ≠ 0 := ne_of_gt hθ
        have hD_ne : relEntropy (mixDist μ (diracDist x) θ) π ≠ 0 := hDθ.ne'
        rw [entropicRatio_apply, entropicRatio_apply, mixDist_dirac_vecMul]
        field_simp [hθ_ne, hD_ne, hH_pos.ne']
        ring
      have hgt := hquot_atTop.eventually (eventually_gt_atTop (0 : ℝ))
      have hmix_ev : ∀ᶠ θ : ℝ in 𝓝[>] 0, mixDist μ (diracDist x) θ ≠ π :=
        nhdsWithin_le_nhds hmix_ne
      obtain ⟨θ, ⟨hq_pos, hθ_pos⟩, hne_θ⟩ := ((hgt.and self_mem_nhdsWithin).and hmix_ev).exists
      have hmax_θ := hmax (mixDist μ (diracDist x) θ)
        (isProbDist_mixDist hμ (isProbDist_diracDist x) (le_of_lt hθ_pos)) hne_θ
      have hdiff_pos : 0 < entropicRatio P π (mixDist μ (diracDist x) θ) - entropicRatio P π μ := by
        have := mul_pos hq_pos hθ_pos
        rwa [div_mul_cancel₀ _ (ne_of_gt hθ_pos)] at this
      linarith
    · have hμx_pos : 0 < μ x := lt_of_le_of_ne (hμ.nonneg x) (Ne.symm hμx)
      have hsupp_mu : ∀ z : X, μ z = 0 → diracDist x z = 0 := fun z hz0 ↦ by
        rw [diracDist_apply]
        split_ifs with hzx
        · subst hzx; exact absurd hz0 hμx
        · rfl
      have hsupp_P : ∀ y : X, (μ ᵥ* P) y = 0 → P x y = 0 := fun y hy0 ↦ by
        by_contra hPxy
        have hPxy_pos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy)
        have hle : μ x * P x y ≤ (μ ᵥ* P) y :=
          Finset.single_le_sum (fun z _ ↦ mul_nonneg (hμ.nonneg z) (hP.nonneg z y))
            (Finset.mem_univ x)
        linarith [mul_pos hμx_pos hPxy_pos]
      have hLHS_pos : ∀ y : X, P x y = 0 ∨ 0 < (μ ᵥ* P) y / π y := fun y ↦ by
        by_cases hPxy : P x y = 0
        · exact Or.inl hPxy
        · refine Or.inr (div_pos ?_ (hπ_pos y))
          by_contra hle
          exact hPxy (hsupp_P y (le_antisymm (not_lt.mp hle) (hμP.nonneg y)))
      rw [sum_mul_logEReal_eq_coe_of_pos hLHS_pos,
        logEReal_of_pos (div_pos hμx_pos (hπ_pos x)), ← EReal.coe_mul]
      congr 1
      have hD_deriv := hasDerivAt_relEntropy_mixDist hμ (isProbDist_diracDist x) hπ_pos hsupp_mu
      have hN_deriv : HasDerivAt (fun θ ↦ relEntropy (mixDist μ (diracDist x) θ ᵥ* P) π)
          (∑ y : X, P x y * Real.log ((μ ᵥ* P) y / π y) - relEntropy (μ ᵥ* P) π) 0 := by
        simpa only [mixDist_dirac_vecMul] using
          hasDerivAt_relEntropy_mixDist hμP (isProbDist_row hP x) hπ_pos hsupp_P
      have hQ_deriv := (hN_deriv.div hD_deriv
        (by simpa [mixDist_zero] using hH_pos.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun θ ↦ (entropicRatio_apply P π _).symm)
      have hloc : IsLocalMax (fun θ : ℝ ↦ entropicRatio P π (mixDist μ (diracDist x) θ)) 0 := by
        have h1 : ∀ᶠ θ : ℝ in 𝓝 0, -1 < θ := Ioi_mem_nhds (by norm_num)
        have h2 : ∀ᶠ θ : ℝ in 𝓝 0, -μ x < θ := Ioi_mem_nhds (neg_lt_zero.mpr hμx_pos)
        refine (hmix_ne.and (h1.and (h2.mono fun _ h ↦ h.le))).mono fun θ ⟨hne, h1', hx'⟩ ↦ ?_
        simpa [mixDist_zero] using hmax _ (isProbDist_mixDist_dirac hμ x h1' hx') hne
      have hderiv0 := hloc.hasDerivAt_eq_zero hQ_deriv
      simp only [mixDist_zero] at hderiv0
      rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hH_pos.ne')] at hderiv0
      have hsum_dirac : ∑ z : X, diracDist x z * Real.log (μ z / π z) =
          Real.log (μ x / π x) := by
        simp [diracDist_apply]
      rw [hsum_dirac] at hderiv0
      have hmul : (∑ y : X, P x y * Real.log ((μ ᵥ* P) y / π y)) * relEntropy μ π =
          relEntropy (μ ᵥ* P) π * Real.log (μ x / π x) := by
        linarith
      rw [entropicRatio_apply, div_mul_eq_mul_div, eq_div_iff hH_pos.ne']
      exact hmul

end OptimizerEquation

/-! ### 3. Linearization near the stationary distribution -/

section Linearization

variable {X : Type*}

private lemma relEntropy_eq_sum_mul_klFun [Fintype X] {ν π : X → ℝ} (hν : IsProbDist ν)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    relEntropy ν π = ∑ x : X, π x * InformationTheory.klFun (ν x / π x) := by
  rw [relEntropy_def]
  have hpt (x : X) :
      ν x * Real.log (ν x / π x) = π x * InformationTheory.klFun (ν x / π x) + (ν x - π x) := by
    rw [InformationTheory.klFun]
    have hpx : π x ≠ 0 := (hπ_pos x).ne'
    field_simp [hpx]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hν.sum_eq_one, hπ.sum_eq_one,
    sub_self, add_zero]

private lemma nonneg_on_Icc_of_hasDerivAt {b : ℝ} (hb : 0 ≤ b) {g g' : ℝ → ℝ}
    (hg0 : g 0 = 0) (hcont : ContinuousOn g (Set.Icc 0 b))
    (hderiv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Ioo 0 b, 0 ≤ g' t) :
    ∀ t ∈ Set.Icc 0 b, 0 ≤ g t := by
  intro t ht
  have hmono : MonotoneOn g (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont
      (fun s hs ↦ (hderiv s (interior_Icc (a := (0 : ℝ)) (b := b) ▸ hs)).differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Ioo 0 b := interior_Icc (a := (0 : ℝ)) (b := b) ▸ hs
        rw [(hderiv s hs').deriv]
        exact hnn s hs')
  simpa [hg0] using hmono ⟨le_rfl, hb⟩ ht ht.1

private lemma hasDerivAt_klFun_one_add {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ InformationTheory.klFun (1 + s)) (Real.log (1 + t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
  simpa [Function.comp_def] using (InformationTheory.hasDerivAt_klFun ht).comp t hd

private lemma hasDerivAt_klFun_one_sub {t : ℝ} (ht : 1 - t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ InformationTheory.klFun (1 - s)) (-Real.log (1 - t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
  simpa [Function.comp_def] using (InformationTheory.hasDerivAt_klFun ht).comp t hd

private lemma klFun_one_add_bounds {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    (1 / 2 - |θ|) * θ ^ 2 ≤ InformationTheory.klFun (1 + θ) ∧
      InformationTheory.klFun (1 + θ) ≤ (1 / 2 + |θ|) * θ ^ 2 := by
  rcases le_total 0 θ with hnn | hnp
  · have hθ_le : θ ≤ 1 / 2 := (abs_of_nonneg hnn).symm ▸ hθ
    have hlow : θ ^ 2 / 2 - θ ^ 3 / 6 ≤ InformationTheory.klFun (1 + θ) := by
      have h0 := nonneg_on_Icc_of_hasDerivAt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (g := fun t ↦ InformationTheory.klFun (1 + t) - (t ^ 2 / 2 - t ^ 3 / 6))
        (g' := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2))
        (by simp [InformationTheory.klFun_one])
        (((InformationTheory.continuous_klFun.comp (continuous_const.add continuous_id)).sub
          (((continuous_pow 2).div_const 2).sub
            ((continuous_pow 3).div_const 6))).continuousOn)
        (fun t ht ↦ by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 6) (t - t ^ 2 / 2) t := by
            convert ((hasDerivAt_pow 2 t).div_const 2).sub
              ((hasDerivAt_pow 3 t).div_const 6) using 1
            ring
          exact (hasDerivAt_klFun_one_add (by linarith [ht.1])).sub hp)
        (fun t ht ↦ sub_nonneg.mpr (log_one_add_ge_sub_half_sq ht.1.le))
        θ ⟨hnn, hθ_le⟩
      linarith
    have hupp : InformationTheory.klFun (1 + θ) ≤ θ ^ 2 / 2 := by
      have h0 := nonneg_on_Icc_of_hasDerivAt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (g := fun t ↦ t ^ 2 / 2 - InformationTheory.klFun (1 + t))
        (g' := fun t ↦ t - Real.log (1 + t))
        (by simp [InformationTheory.klFun_one])
        (((continuous_pow 2).div_const 2).sub
          (InformationTheory.continuous_klFun.comp
            (continuous_const.add continuous_id))).continuousOn
        (fun t ht ↦ by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1
            ring
          exact hp.sub (hasDerivAt_klFun_one_add (by linarith [ht.1])))
        (fun t ht ↦ by linarith [Real.log_le_sub_one_of_pos (by linarith [ht.1] : 0 < 1 + t)])
        θ ⟨hnn, hθ_le⟩
      linarith
    rw [abs_of_nonneg hnn]
    exact ⟨by nlinarith [pow_nonneg hnn 3], by nlinarith [pow_nonneg hnn 3]⟩
  · set u : ℝ := -θ
    have hu0 : 0 ≤ u := neg_nonneg.mpr hnp
    have hu_le : u ≤ 1 / 2 := by
      have : |u| = |θ| := abs_neg θ
      linarith [abs_of_nonneg hu0]
    have hlow : u ^ 2 / 2 ≤ InformationTheory.klFun (1 - u) := by
      have h0 := nonneg_on_Icc_of_hasDerivAt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (g := fun t ↦ InformationTheory.klFun (1 - t) - t ^ 2 / 2)
        (g' := fun t ↦ -Real.log (1 - t) - t)
        (by simp [InformationTheory.klFun_one])
        ((InformationTheory.continuous_klFun.comp (continuous_const.sub continuous_id)).sub
          ((continuous_pow 2).div_const 2)).continuousOn
        (fun t ht ↦ by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1
            ring
          exact (hasDerivAt_klFun_one_sub (by linarith [ht.2])).sub hp)
        (fun t ht ↦ by linarith [Real.log_le_sub_one_of_pos (by linarith [ht.2] : 0 < 1 - t)])
        u ⟨hu0, hu_le⟩
      linarith
    have hupp : InformationTheory.klFun (1 - u) ≤ u ^ 2 / 2 + 2 * u ^ 3 / 3 := by
      have h0 := nonneg_on_Icc_of_hasDerivAt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (g := fun t ↦ t ^ 2 / 2 + 2 * t ^ 3 / 3 - InformationTheory.klFun (1 - t))
        (g' := fun t ↦ t + 2 * t ^ 2 + Real.log (1 - t))
        (by simp [InformationTheory.klFun_one])
        ((((continuous_pow 2).div_const 2).add
          (((continuous_pow 3).const_mul 2).div_const 3)).sub
          (InformationTheory.continuous_klFun.comp
            (continuous_const.sub continuous_id))).continuousOn
        (fun t ht ↦ by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 + 2 * s ^ 3 / 3) (t + 2 * t ^ 2) t := by
            convert ((hasDerivAt_pow 2 t).div_const 2).add
              (((hasDerivAt_pow 3 t).const_mul 2).div_const 3) using 1
            ring
          convert hp.sub (hasDerivAt_klFun_one_sub (by linarith [ht.2])) using 1
          ring)
        (fun t ht ↦ by
          have h1t : 0 < 1 - t := by linarith [ht.2]
          have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
          rw [Real.log_inv] at hlog
          have hrem : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
            rw [inv_eq_one_div, div_sub_one h1t.ne', div_le_iff₀ h1t]
            nlinarith [sq_nonneg t, ht.1, ht.2]
          linarith)
        u ⟨hu0, hu_le⟩
      linarith
    rw [abs_of_nonpos hnp, show (1 : ℝ) + θ = 1 - u by simp [u], show θ ^ 2 = u ^ 2 by simp [u]]
    exact ⟨by nlinarith [pow_nonneg hu0 3], by nlinarith [pow_nonneg hu0 3]⟩

private lemma l2Inner_adjointMatrix_mulVec_self [Fintype X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hπ_ne : ∀ x, π x ≠ 0) (h : X → ℝ) :
    l2Inner π (adjointMatrix P π *ᵥ h) (adjointMatrix P π *ᵥ h) =
      l2Inner π h ((P * adjointMatrix P π) *ᵥ h) := by
  have hadj := l2Inner_mulVec_eq_adjointMatrix (P := P) hπ_ne (adjointMatrix P π *ᵥ h) h
  rw [Matrix.mulVec_mulVec, l2Inner_comm] at hadj
  exact hadj.symm

private lemma l2Inner_mulVec_le_secondEigenvalue [Fintype X] [DecidableEq X] [Nontrivial X]
    {Q : Matrix X X ℝ} {π : X → ℝ} (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {h : X → ℝ}
    (hh : l2Inner π h (fun _ ↦ 1) = 0) :
    l2Inner π h (Q *ᵥ h) ≤ Q.secondEigenvalue * l2Inner π h h := by
  let b := Matrix.meanZeroEigenvectorBasis hQ hrev hπ_pos
  let eigs := Matrix.meanZeroEigenvalues hQ hrev hπ_pos
  let T := Matrix.symmetrizedMarkovRestrict hQ hrev hπ_pos
  let v : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x ↦ √(π x) * h x)
  have hv : v ∈ Matrix.meanZeroSubmodule π :=
    (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg h).mpr hh
  let w : Matrix.meanZeroSubmodule π := ⟨v, hv⟩
  have hTw : (T w : EuclideanSpace ℝ X) =
      WithLp.toLp 2 (fun x ↦ √(π x) * (Q *ᵥ h) x) := by
    rw [Matrix.coe_symmetrizedMarkovRestrict_apply]
    ext x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.symmetrizedMarkov_apply,
      PiLp.toLp_apply, Finset.mul_sum, w, v]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos y)).ne'
    field_simp [hsy]
  have hinner_L : l2Inner π h (Q *ᵥ h) = ⟪w, T w⟫ := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ.nonneg h (Q *ᵥ h), ← hTw]
    rfl
  have hinner_norm : l2Inner π h h = ⟪w, w⟫ := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ.nonneg h h]
    rfl
  have hspec_T : ⟪w, T w⟫ = ∑ j, eigs j * ⟪b j, w⟫ ^ 2 := by
    rw [← b.sum_inner_mul_inner w (T w)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : ⟪b j, T w⟫ = ⟪T (b j), w⟫ :=
      (Matrix.isSymmetric_symmetrizedMarkovRestrict hQ hrev hπ_pos (b j) w).symm
    have heig : T (b j) = eigs j • b j := Matrix.apply_meanZeroEigenvectorBasis hQ hrev hπ_pos j
    rw [hsym, heig, inner_smul_left, conj_trivial, real_inner_comm w (b j), sq]
    ring
  have hnorm_sum : ⟪w, w⟫ = ∑ j, ⟪b j, w⟫ ^ 2 := by
    rw [← b.sum_inner_mul_inner w w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm w (b j), sq]
  have hle_lam : ∀ j, eigs j ≤ Q.secondEigenvalue := fun j ↦ by
    rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hQ hrev hπ hπ_pos]
    exact Finset.le_sup' eigs (Finset.mem_univ j)
  rw [hinner_L, hinner_norm, hspec_T, hnorm_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle_lam j) (sq_nonneg _)

private lemma exists_meanZero_eigenvector_secondEigenvalue [Fintype X] [DecidableEq X]
    [Nontrivial X] {Q : Matrix X X ℝ} {π : X → ℝ} (hQ : IsStochasticMatrix Q)
    (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    ∃ φ : X → ℝ, φ ≠ 0 ∧ l2Inner π φ (fun _ ↦ 1) = 0 ∧ Q *ᵥ φ = Q.secondEigenvalue • φ := by
  let b := Matrix.meanZeroEigenvectorBasis hQ hrev hπ_pos
  let eigs := Matrix.meanZeroEigenvalues hQ hrev hπ_pos
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Matrix.meanZeroFin_nonempty hπ) eigs
  have hj_eq : eigs j = Q.secondEigenvalue := by
    rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hQ hrev hπ hπ_pos, hj]
  set u : EuclideanSpace ℝ X := (b j : EuclideanSpace ℝ X)
  have hmul (x : X) : √(π x) * (u x / √(π x)) = u x :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ_pos x)).ne'
  refine ⟨fun x ↦ u x / √(π x), fun hφ ↦ ?_, ?_, ?_⟩
  · have hu0 : u = 0 := by
      ext x; rw [← hmul x, congrFun hφ x, Pi.zero_apply, mul_zero]; rfl
    have hnorm1 : ‖u‖ = 1 := b.orthonormal.norm_eq_one j
    simp [hu0] at hnorm1
  · refine (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg _).mp ?_
    rw [show (WithLp.toLp 2 (fun x ↦ √(π x) * (u x / √(π x))) : EuclideanSpace ℝ X) = u by
      ext x; exact hmul x]
    exact (b j).2
  · rw [Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ_pos, funext hmul, ← hj_eq]
    exact Matrix.mulVec_meanZeroEigenvectorBasis hQ hrev hπ_pos j

private lemma secondEigenvalue_mul_adjointMatrix_nonneg [Fintype X] [DecidableEq X] [Nontrivial X]
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    0 ≤ (P * adjointMatrix P π).secondEigenvalue := by
  let Q := P * adjointMatrix P π
  have hQ : IsStochasticMatrix Q := hP.mul (isStochasticMatrix_adjointMatrix hP hstat hπ_pos)
  have hrev : IsReversibleMeasure Q π :=
    isReversibleMeasure_mul_adjointMatrix P fun x ↦ (hπ_pos x).ne'
  obtain ⟨φ, hφ_ne, _, hQe⟩ := exists_meanZero_eigenvector_secondEigenvalue hQ hrev hπ hπ_pos
  have hpos_norm : 0 < l2Inner π φ φ := by
    rw [l2Inner_def]
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, φ x₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hφ_ne (funext h0)
    exact lt_of_lt_of_le (mul_pos (hπ_pos x₀) (mul_self_pos.mpr hx₀))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ_pos x).le (mul_self_nonneg _))
        (Finset.mem_univ x₀))
  have hinner_nn : 0 ≤ Q.secondEigenvalue * l2Inner π φ φ := by
    have h1 : Q.secondEigenvalue * l2Inner π φ φ = l2Inner π φ (Q *ᵥ φ) := by
      rw [hQe, l2Inner_comm π φ (Q.secondEigenvalue • φ), l2Inner_smul_left]
    rw [h1, ← l2Inner_adjointMatrix_mulVec_self (fun x ↦ (hπ_pos x).ne') φ]
    exact l2Inner_self_nonneg hπ.nonneg _
  exact nonneg_of_mul_nonneg_left hinner_nn hpos_norm

private lemma secondEigenvalue_le_one_sub_ollivierCurvature [Fintype X] [DecidableEq X]
    [Nontrivial X] [MetricSpace X] {Q : Matrix X X ℝ} {π : X → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) :
    Q.secondEigenvalue ≤ 1 - ollivierCurvature Q := by
  obtain ⟨φ, hφ_ne, hmean, hQe⟩ := exists_meanZero_eigenvector_secondEigenvalue hQ hrev hπ hπ_pos
  have hφ_nonconst : ¬ ∀ x y : X, φ x = φ y := fun hc ↦ by
    obtain ⟨x₀⟩ := hπ.nonempty
    have hsum : l2Inner π φ (fun _ ↦ 1) = φ x₀ := by
      rw [l2Inner_def]
      calc
        ∑ x : X, π x * (φ x * 1) = ∑ x : X, π x * φ x₀ :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hc x x₀, mul_one]
        _ = φ x₀ := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]
    rw [hmean] at hsum
    exact hφ_ne (funext fun x ↦ (hc x x₀).trans hsum.symm)
  have hlip_pos : 0 < lipConst φ :=
    lt_of_le_of_ne (lipConst_nonneg φ) (Ne.symm (mt (lipConst_eq_zero_iff φ).mp hφ_nonconst))
  have hbound := lipConst_mulVec_le_ollivierCurvature (exists_pair_ne X) hQ φ
  rw [hQe, lipConst_smul] at hbound
  exact (le_abs_self _).trans (le_of_mul_le_mul_right hbound hlip_pos)

/-- Linearization near equilibrium: for any sequence $\mu_n \in \mathcal{P}(X) \setminus \{\pi\}$
converging to $\pi$,
$\limsup_{n \to \infty} \mathcal{H}(\mu_n) \le 1 - \kappa(P P^\star)$. -/
theorem limsup_entropicRatio_le [Fintype X] [MetricSpace X] {P : Matrix X X ℝ}
    {π : X → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {μ : ℕ → X → ℝ}
    (hμ : ∀ n, IsProbDist (μ n)) (hμ_ne : ∀ n, μ n ≠ π) (htend : Tendsto μ atTop (𝓝 π)) :
    Filter.limsup (fun n ↦ entropicRatio P π (μ n)) atTop ≤
      1 - ollivierCurvature (P * adjointMatrix P π) := by
  classical
  have h_nontriv : Nontrivial X := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hμ_ne 0 (funext fun x ↦ by
      have h1 : ∀ y : X, y = x := fun y ↦ Subsingleton.elim y x
      have hs := (hμ 0).sum_eq_one.trans hπ.sum_eq_one.symm
      simpa [Finset.sum_eq_single x (fun y _ hy ↦ absurd (h1 y) hy)] using hs)
  let Q := P * adjointMatrix P π
  have hP_adj : IsStochasticMatrix (adjointMatrix P π) :=
    isStochasticMatrix_adjointMatrix hP hstat hπ_pos
  have hQ : IsStochasticMatrix Q := hP.mul hP_adj
  have hQ_rev : IsReversibleMeasure Q π :=
    isReversibleMeasure_mul_adjointMatrix P fun x ↦ (hπ_pos x).ne'
  have hlam_nn : 0 ≤ Q.secondEigenvalue :=
    secondEigenvalue_mul_adjointMatrix_nonneg hP hstat hπ hπ_pos
  have hlam_le : Q.secondEigenvalue ≤ 1 - ollivierCurvature Q :=
    secondEigenvalue_le_one_sub_ollivierCurvature hQ hQ_rev hπ hπ_pos
  have h_le_lam : Filter.limsup (fun n ↦ entropicRatio P π (μ n)) atTop ≤ Q.secondEigenvalue := by
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ entropicRatio P π (μ n)) :=
      ⟨0, fun a ha ↦ let ⟨n, hn⟩ := (eventually_map.mp ha).exists
        (entropicRatio_nonneg hP (hμ n) hπ hπ_pos).trans hn⟩
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ entropicRatio P π (μ n)) :=
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦
        entropicRatio_le_one hP hstat (hμ n) hπ hπ_pos)⟩
    refine (Filter.limsup_le_iff' hcobdd hbdd).mpr fun z hz ↦ ?_
    have hcont_eps : ContinuousAt (fun ε : ℝ ↦ (1 / 2 + ε) * Q.secondEigenvalue / (1 / 2 - ε)) 0 :=
      ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hval0 : (1 / 2 + (0 : ℝ)) * Q.secondEigenvalue / (1 / 2 - 0) < z := by
      norm_num; exact hz
    have heps_mem : ∀ᶠ ε : ℝ in 𝓝 0, (1 / 2 + ε) * Q.secondEigenvalue / (1 / 2 - ε) < z :=
      hcont_eps.eventually (Iio_mem_nhds hval0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp heps_mem
    let ε : ℝ := min (δ / 2) (1 / 4)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
    have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε_lt : (1 / 2 + ε) * Q.secondEigenvalue / (1 / 2 - ε) < z := by
      apply hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    let h : ℕ → X → ℝ := fun n x ↦ μ n x / π x - 1
    let g : ℕ → X → ℝ := fun n ↦ adjointMatrix P π *ᵥ h n
    have hh_tend : ∀ x : X, Tendsto (fun n ↦ h n x) atTop (𝓝 0) := fun x ↦ by
      have hx := (continuous_apply x).continuousAt.tendsto.comp htend
      simpa [h, div_self (hπ_pos x).ne'] using (hx.div_const (π x)).sub_const 1
    have hg_tend : ∀ y : X, Tendsto (fun n ↦ g n y) atTop (𝓝 0) := fun y ↦ by
      simp only [g, Matrix.mulVec, dotProduct]
      simpa using tendsto_finsetSum Finset.univ fun x _ ↦
        (tendsto_const_nhds (x := adjointMatrix P π y x)).mul (hh_tend x)
    have hsmall_h : ∀ᶠ n : ℕ in atTop, ∀ x : X, |h n x| ≤ ε :=
      Filter.eventually_all.mpr fun x ↦
        ((hh_tend x).abs.eventually (Iio_mem_nhds (by simpa using hε_pos))).mono fun _ hl ↦ hl.le
    have hsmall_g : ∀ᶠ n : ℕ in atTop, ∀ y : X, |g n y| ≤ ε :=
      Filter.eventually_all.mpr fun y ↦
        ((hg_tend y).abs.eventually (Iio_mem_nhds (by simpa using hε_pos))).mono fun _ hl ↦ hl.le
    refine (hsmall_h.and hsmall_g).mono fun n ⟨hnh, hng⟩ ↦ ?_
    have hh_mean : l2Inner π (h n) (fun _ ↦ 1) = 0 := by
      simp only [l2Inner_def, h, mul_one]
      have hterm (x : X) : π x * (μ n x / π x - 1) = μ n x - π x := by
        field_simp [(hπ_pos x).ne']
      simp_rw [hterm, Finset.sum_sub_distrib, (hμ n).sum_eq_one, hπ.sum_eq_one, sub_self]
    have hh_pos : 0 < l2Inner π (h n) (h n) := by
      have hne_h : h n ≠ 0 := fun h0 ↦ hμ_ne n (funext fun x ↦ by
        have hx := congrFun h0 x
        simp only [h, Pi.zero_apply, sub_eq_zero] at hx
        exact (div_eq_one_iff_eq (hπ_pos x).ne').mp hx)
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, h n x₀ ≠ 0 := by
        by_contra hc; push Not at hc; exact hne_h (funext hc)
      rw [l2Inner_def]
      exact lt_of_lt_of_le (mul_pos (hπ_pos x₀) (mul_self_pos.mpr hx₀))
        (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ_pos x).le (mul_self_nonneg _))
          (Finset.mem_univ x₀))
    have hg_eq (y : X) : (μ n ᵥ* P) y / π y = 1 + g n y := by
      rw [← adjointMatrix_mulVec_div (fun x ↦ (hπ_pos x).ne') (μ n) y]
      have hsplit : (fun z ↦ μ n z / π z) = (fun _ ↦ (1 : ℝ)) + h n := by
        ext z; simp [h]
      rw [hsplit, Matrix.mulVec_add]
      have hones : (adjointMatrix P π *ᵥ fun _ ↦ (1 : ℝ)) y = 1 := by
        simpa [Matrix.mulVec, dotProduct] using hP_adj.row_sum y
      simp [g, hones]
    have hH_low : (1 / 2 - ε) * l2Inner π (h n) (h n) ≤ relEntropy (μ n) π := by
      rw [relEntropy_eq_sum_mul_klFun (hμ n) hπ hπ_pos, l2Inner_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hb := (klFun_one_add_bounds ((hnh x).trans hε_half.le)).1
      have hsq : (1 / 2 - ε) * (h n x * h n x) ≤ (1 / 2 - |h n x|) * (h n x) ^ 2 := by
        rw [← sq]; exact mul_le_mul_of_nonneg_right (by linarith [hnh x]) (sq_nonneg _)
      rw [show μ n x / π x = 1 + h n x by simp [h]]
      calc
        (1 / 2 - ε) * (π x * (h n x * h n x)) = π x * ((1 / 2 - ε) * (h n x * h n x)) := by ring
        _ ≤ π x * InformationTheory.klFun (1 + h n x) :=
            mul_le_mul_of_nonneg_left (hsq.trans hb) (hπ_pos x).le
    have hHP_upp : relEntropy (μ n ᵥ* P) π ≤ (1 / 2 + ε) * l2Inner π (g n) (g n) := by
      rw [relEntropy_eq_sum_mul_klFun (hP.vecMul_isProbDist (hμ n)) hπ hπ_pos, l2Inner_def,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hb := (klFun_one_add_bounds ((hng y).trans hε_half.le)).2
      have hsq : (1 / 2 + |g n y|) * (g n y) ^ 2 ≤ (1 / 2 + ε) * (g n y * g n y) := by
        rw [← sq]; exact mul_le_mul_of_nonneg_right (by linarith [hng y]) (sq_nonneg _)
      rw [hg_eq y]
      calc
        π y * InformationTheory.klFun (1 + g n y)
            ≤ π y * ((1 / 2 + ε) * (g n y * g n y)) :=
              mul_le_mul_of_nonneg_left (hb.trans hsq) (hπ_pos y).le
        _ = (1 / 2 + ε) * (π y * (g n y * g n y)) := by ring
    have hL2_le : l2Inner π (g n) (g n) ≤ Q.secondEigenvalue * l2Inner π (h n) (h n) := by
      change l2Inner π (adjointMatrix P π *ᵥ h n) (adjointMatrix P π *ᵥ h n) ≤ _
      rw [l2Inner_adjointMatrix_mulVec_self (fun x ↦ (hπ_pos x).ne') (h n)]
      exact l2Inner_mulVec_le_secondEigenvalue hQ hQ_rev hπ hπ_pos hh_mean
    have hden_pos : 0 < (1 / 2 - ε) * l2Inner π (h n) (h n) := mul_pos (by linarith) hh_pos
    have hnum_le : relEntropy (μ n ᵥ* P) π ≤
        ((1 / 2 + ε) * Q.secondEigenvalue) * l2Inner π (h n) (h n) := by
      calc
        relEntropy (μ n ᵥ* P) π ≤ (1 / 2 + ε) * l2Inner π (g n) (g n) := hHP_upp
        _ ≤ (1 / 2 + ε) * (Q.secondEigenvalue * l2Inner π (h n) (h n)) :=
            mul_le_mul_of_nonneg_left hL2_le (by linarith)
        _ = ((1 / 2 + ε) * Q.secondEigenvalue) * l2Inner π (h n) (h n) := by ring
    rw [entropicRatio_apply]
    calc
      relEntropy (μ n ᵥ* P) π / relEntropy (μ n) π
          ≤ (((1 / 2 + ε) * Q.secondEigenvalue) * l2Inner π (h n) (h n)) /
              ((1 / 2 - ε) * l2Inner π (h n) (h n)) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by linarith) hlam_nn) hh_pos.le)
              hnum_le hden_pos hH_low
      _ = (1 / 2 + ε) * Q.secondEigenvalue / (1 / 2 - ε) := by field_simp [hh_pos.ne']
      _ ≤ z := hε_lt.le
  exact h_le_lam.trans hlam_le

end Linearization

/-! ### 4. Main theorem, semigroup bounds, and total-variation corollary -/

section MainTheorem

variable {X : Type*}

private lemma isCompact_isProbDist [Fintype X] : IsCompact {μ : X → ℝ | IsProbDist μ} := by
  have hsub : {μ : X → ℝ | IsProbDist μ} ⊆ Set.pi Set.univ fun _ : X ↦ Set.Icc (0 : ℝ) 1 :=
    fun μ hμ x _ ↦ ⟨hμ.nonneg x, hμ.le_one x⟩
  have hclosed : IsClosed {μ : X → ℝ | IsProbDist μ} := by
    have h1 : IsClosed (⋂ x : X, {μ : X → ℝ | 0 ≤ μ x}) :=
      isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {μ : X → ℝ | ∑ x : X, μ x = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun x _ ↦ continuous_apply x) continuous_const
    have hset : {μ : X → ℝ | IsProbDist μ} =
        (⋂ x : X, {μ : X → ℝ | 0 ≤ μ x}) ∩ {μ : X → ℝ | ∑ x : X, μ x = 1} := by
      ext μ; simp [isProbDist_iff]
    rw [hset]
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma ollivierCurvature_le_entropicContraction_of_pos [Fintype X] [Nontrivial X]
    [MetricSpace X] {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hP_pos : ∀ x y, 0 < P x y) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (hSec : HasNonnegSectionalCurvature (adjointMatrix P π)) :
    ollivierCurvature P ≤ entropicContraction P π := by
  classical
  have hpair := exists_pair_ne X
  have hAdj : IsStochasticMatrix (adjointMatrix P π) :=
    isStochasticMatrix_adjointMatrix hP hstat hπ_pos
  have hAdj_curv : 0 ≤ ollivierCurvature (adjointMatrix P π) :=
    (hasGeometricContraction_iff_le_ollivierCurvature hpair hAdj 0).mp
      (hasGeometricContraction_zero_of_hasNonnegSectionalCurvature hAdj hSec)
  obtain ⟨r, -, hr_tend, hr_mem⟩ := exists_seq_tendsto_sSup
    (entropicRatio_set_nonempty P π) (bddAbove_entropicRatio_set hP hstat hπ hπ_pos)
  have hr_ex : ∀ n, ∃ μ : X → ℝ, IsProbDist μ ∧ μ ≠ π ∧ r n = entropicRatio P π μ := hr_mem
  choose μ hμ hμ_ne hμ_eq using hr_ex
  have hμ_tend : Tendsto (fun n ↦ entropicRatio P π (μ n)) atTop
      (𝓝 (1 - entropicContraction P π)) := by
    rw [entropicContraction_def, sub_sub_cancel]
    exact hr_tend.congr fun n ↦ hμ_eq n
  obtain ⟨μs, hμs_prob, φ, hφ_mono, hφ_tend⟩ := isCompact_isProbDist.tendsto_subseq hμ
  have hratio_sub : Tendsto (fun n ↦ entropicRatio P π (μ (φ n))) atTop
      (𝓝 (1 - entropicContraction P π)) :=
    hμ_tend.comp hφ_mono.tendsto_atTop
  by_cases hlim : μs = π
  · rw [hlim] at hφ_tend
    have hlimsup_eq : Filter.limsup (fun n ↦ entropicRatio P π (μ (φ n))) atTop =
        1 - entropicContraction P π := hratio_sub.limsup_eq
    have hlin := limsup_entropicRatio_le hP hstat hπ hπ_pos (fun n ↦ hμ (φ n))
      (fun n ↦ hμ_ne (φ n)) hφ_tend
    rw [hlimsup_eq] at hlin
    have hmul := one_sub_ollivierCurvature_mul_le hpair hP hAdj
    have h1P : 0 ≤ 1 - ollivierCurvature P := sub_nonneg.mpr (ollivierCurvature_le_one hpair P)
    have h1Adj : 1 - ollivierCurvature (adjointMatrix P π) ≤ 1 := by linarith
    have hstep : 1 - entropicContraction P π ≤ (1 - ollivierCurvature P) * 1 :=
      hlin.trans (hmul.trans (mul_le_mul_of_nonneg_left h1Adj h1P))
    linarith
  · have hH_ne : relEntropy μs π ≠ 0 := (relEntropy_pos_of_ne hμs_prob hπ hπ_pos hlim).ne'
    have hcont : Tendsto (fun n ↦ entropicRatio P π (μ (φ n))) atTop
        (𝓝 (entropicRatio P π μs)) :=
      (continuousAt_entropicRatio (fun x ↦ (hπ_pos x).ne') hH_ne).tendsto.comp hφ_tend
    have heq_val : entropicRatio P π μs = 1 - entropicContraction P π :=
      tendsto_nhds_unique hcont hratio_sub
    have hmax : ∀ ν : X → ℝ, IsProbDist ν → ν ≠ π →
        entropicRatio P π ν ≤ entropicRatio P π μs := by
      intro ν hν hν_ne
      rw [heq_val, entropicContraction_def, sub_sub_cancel]
      exact le_csSup (bddAbove_entropicRatio_set hP hstat hπ hπ_pos) ⟨ν, hν, hν_ne, rfl⟩
    have hr_nn : 0 ≤ entropicRatio P π μs := entropicRatio_nonneg hP hμs_prob hπ hπ_pos
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · have hEC1 : entropicContraction P π = 1 := by linarith [heq_val, hr0]
      rw [hEC1]
      exact ollivierCurvature_le_one hpair P
    · let f : X → ℝ := fun z ↦ μs z / π z
      obtain ⟨z₀, hz₀⟩ := hμs_prob.exists_pos
      have hPf_pos : ∀ y : X, 0 < (adjointMatrix P π *ᵥ f) y := fun y ↦ by
        rw [adjointMatrix_mulVec_div (fun z ↦ (hπ_pos z).ne') μs y]
        refine div_pos ?_ (hπ_pos y)
        exact lt_of_lt_of_le (mul_pos hz₀ (hP_pos z₀ y))
          (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hμs_prob.nonneg z) (hP.nonneg z y))
            (Finset.mem_univ z₀))
      have hf_pos : ∀ x : X, 0 < f x := fun x ↦ by
        have hopt := optimizer_logEReal_eq hP hstat hπ hπ_pos hμs_prob hlim hmax x
        have hLHS_coe :
            ∑ y : X, (P x y : EReal) * logEReal ((adjointMatrix P π *ᵥ f) y) =
              ((∑ y : X, P x y * Real.log ((adjointMatrix P π *ᵥ f) y) : ℝ) : EReal) :=
          sum_mul_logEReal_eq_coe_of_pos fun y ↦ Or.inr (hPf_pos y)
        by_contra hle
        rw [hLHS_coe, logEReal_of_nonpos (not_lt.mp hle), EReal.coe_mul_bot_of_pos hr_pos] at hopt
        exact EReal.coe_ne_bot _ hopt
      have hreal_eq : P *ᵥ (fun y ↦ Real.log ((adjointMatrix P π *ᵥ f) y)) =
          entropicRatio P π μs • (fun x ↦ Real.log (f x)) := by
        ext x
        have hopt := optimizer_logEReal_eq hP hstat hπ hπ_pos hμs_prob hlim hmax x
        rw [sum_mul_logEReal_eq_coe_of_pos (fun y ↦ Or.inr (hPf_pos y)),
          logEReal_of_pos (hf_pos x), ← EReal.coe_mul] at hopt
        exact EReal.coe_injective hopt
      have hlog_nonconst : ¬ ∀ x y : X, Real.log (f x) = Real.log (f y) := fun hc ↦ by
        obtain ⟨x₀⟩ := hπ.nonempty
        have hf_const : ∀ x : X, f x = f x₀ := fun x ↦
          Real.log_injOn_pos (hf_pos x) (hf_pos x₀) (hc x x₀)
        have hfx₀ : f x₀ = 1 := by
          have h1 : ∑ x : X, π x * f x = 1 := by
            calc
              ∑ x : X, π x * f x = ∑ x : X, μs x :=
                Finset.sum_congr rfl fun x _ ↦ by
                  simp only [f]; field_simp [(hπ_pos x).ne']
              _ = 1 := hμs_prob.sum_eq_one
          calc
            f x₀ = ∑ x : X, π x * f x₀ := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]
            _ = ∑ x : X, π x * f x := Finset.sum_congr rfl fun x _ ↦ by rw [hf_const x]
            _ = 1 := h1
        exact hlim (funext fun x ↦ (div_eq_one_iff_eq (hπ_pos x).ne').mp ((hf_const x).trans hfx₀))
      have hlip_pos : 0 < lipConst (fun x ↦ Real.log (f x)) :=
        lt_of_le_of_ne (lipConst_nonneg _) (Ne.symm (mt (lipConst_eq_zero_iff _).mp hlog_nonconst))
      have h1 : entropicRatio P π μs * lipConst (fun x ↦ Real.log (f x)) ≤
          (1 - ollivierCurvature P) * lipConst (fun y ↦ Real.log ((adjointMatrix P π *ᵥ f) y)) := by
        calc
          entropicRatio P π μs * lipConst (fun x ↦ Real.log (f x))
              = |entropicRatio P π μs| * lipConst (fun x ↦ Real.log (f x)) := by
                rw [abs_of_pos hr_pos]
          _ = lipConst (entropicRatio P π μs • fun x ↦ Real.log (f x)) :=
              (lipConst_smul _ _).symm
          _ = lipConst (P *ᵥ fun y ↦ Real.log ((adjointMatrix P π *ᵥ f) y)) := by rw [← hreal_eq]
          _ ≤ (1 - ollivierCurvature P) *
                lipConst (fun y ↦ Real.log ((adjointMatrix P π *ᵥ f) y)) :=
              lipConst_mulVec_le_ollivierCurvature hpair hP _
      have h2 : (1 - ollivierCurvature P) *
            lipConst (fun y ↦ Real.log ((adjointMatrix P π *ᵥ f) y)) ≤
          (1 - ollivierCurvature P) * lipConst (fun x ↦ Real.log (f x)) :=
        mul_le_mul_of_nonneg_left
          (lipConst_log_adjointMatrix_mulVec_le hP hstat hπ_pos hSec hf_pos)
          (sub_nonneg.mpr (ollivierCurvature_le_one hpair P))
      have hle_ratio : entropicRatio P π μs ≤ 1 - ollivierCurvature P :=
        le_of_mul_le_mul_right (h1.trans h2) hlip_pos
      linarith

/-- **Main theorem**: if $P^\star$ has non-negative sectional curvature and $P$ satisfies geometric
contraction with rate $\kappa$, then $P$ satisfies entropic contraction relative to $\pi$ with
the same rate $\kappa$. -/
theorem hasEntropicContraction_of_hasGeometricContraction [Fintype X] [MetricSpace X]
    {P : Matrix X X ℝ} {π : X → ℝ} {κ : ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hSec : HasNonnegSectionalCurvature (adjointMatrix P π))
    (hGC : HasGeometricContraction P κ) :
    HasEntropicContraction P π κ := by
  classical
  by_cases hnt : Nontrivial X
  · have hpair := exists_pair_ne X
    have hκ : κ ≤ 1 :=
      ((hasGeometricContraction_iff_le_ollivierCurvature hpair hP κ).mp hGC).trans
        (ollivierCurvature_le_one hpair P)
    let Pπ : Matrix X X ℝ := Matrix.of fun _ y ↦ π y
    have hPπ_sec : HasNonnegSectionalCurvature Pπ := by
      intro x y
      refine ⟨Matrix.diagonal π, ?_, fun x' y' hgt ↦ ?_⟩
      · simpa [Pπ] using isCouplingMatrix_diagonal hπ.nonneg
      · have hne : x' ≠ y' := fun h ↦ by
          rw [h] at hgt; simp only [dist_self] at hgt; exact hgt.not_ge dist_nonneg
        exact Matrix.diagonal_apply_ne π hne
    let Pε : ℝ → Matrix X X ℝ := fun ε ↦ (1 - ε) • P + ε • Pπ
    have hε_ec : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        HasEntropicContraction (Pε ε) π ((1 - ε) * κ + ε) := by
      intro ε hε
      have hε0 : 0 < ε := hε.1
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
      have hPε : IsStochasticMatrix (Pε ε) := by
        refine ⟨fun x y ↦ add_nonneg (mul_nonneg h1ε.le (hP.nonneg x y))
          (mul_nonneg hε0.le (hπ_pos y).le), fun x ↦ ?_⟩
        simp only [Pε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pπ, Matrix.of_apply,
          Finset.sum_add_distrib, ← Finset.mul_sum, hP.row_sum x, hπ.sum_eq_one]
        ring
      have hPε_pos : ∀ x y : X, 0 < Pε ε x y := fun x y ↦
        add_pos_of_nonneg_of_pos (mul_nonneg h1ε.le (hP.nonneg x y)) (mul_pos hε0 (hπ_pos y))
      have hPε_stat : IsStationaryMeasure (Pε ε) π := by
        rw [isStationaryMeasure_iff]
        have hPπ_stat : π ᵥ* Pπ = π := by
          ext y; simp only [Matrix.vecMul, dotProduct, Pπ, Matrix.of_apply, ← Finset.sum_mul,
            hπ.sum_eq_one, one_mul]
        simp only [Pε, Matrix.vecMul_add, Matrix.vecMul_smul,
          (isStationaryMeasure_iff P π).mp hstat, hPπ_stat]
        ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hPε_adj : adjointMatrix (Pε ε) π = (1 - ε) • adjointMatrix P π + ε • Pπ := by
        ext x y
        simp only [Pε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, adjointMatrix_apply,
          Pπ, Matrix.of_apply]
        field_simp [(hπ_pos x).ne']
      have hPε_sec : HasNonnegSectionalCurvature (adjointMatrix (Pε ε) π) := by
        rw [hPε_adj]
        simpa using hasNonnegSectionalCurvature_sum (Finset.univ : Finset Bool)
          (w := fun b ↦ if b then 1 - ε else ε) (fun b _ ↦ by cases b <;> dsimp <;> linarith)
          (P := fun b ↦ if b then adjointMatrix P π else Pπ)
          (fun b _ ↦ by cases b with | false => exact hPπ_sec | true => exact hSec)
      have hPε_GC : HasGeometricContraction (Pε ε) ((1 - ε) * κ + ε) := by
        refine (hasGeometricContraction_iff_forall_dirac hPε _).mpr fun x y ↦ ?_
        have hconv := wassersteinDist_sum_le (Finset.univ : Finset Bool)
          (w := fun b ↦ if b then 1 - ε else ε) (fun b _ ↦ by cases b <;> dsimp <;> linarith)
          (by simp) (μ := fun b ↦ if b then P x else π)
          (fun b _ ↦ by cases b with | false => exact hπ | true => exact isProbDist_row hP x)
          (ν := fun b ↦ if b then P y else π)
          (fun b _ ↦ by cases b with | false => exact hπ | true => exact isProbDist_row hP y)
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, wassersteinDist_self, mul_zero,
          add_zero] at hconv
        have hrow_eq (z : X) : Pε ε z = (1 - ε) • P z + ε • π := by ext w; simp [Pε, Pπ]
        calc
          wassersteinDist (Pε ε x) (Pε ε y)
              = wassersteinDist ((1 - ε) • P x + ε • π) ((1 - ε) • P y + ε • π) := by
                  rw [hrow_eq x, hrow_eq y]
          _ ≤ (1 - ε) * wassersteinDist (P x) (P y) := hconv
          _ ≤ (1 - ε) * ((1 - κ) * dist x y) :=
              mul_le_mul_of_nonneg_left ((hasGeometricContraction_iff_forall_dirac hP κ).mp hGC x y)
                h1ε.le
          _ = (1 - ((1 - ε) * κ + ε)) * dist x y := by ring
      have hcurv := ollivierCurvature_le_entropicContraction_of_pos hPε hPε_pos hPε_stat hπ
        hπ_pos hPε_sec
      have hle_k : (1 - ε) * κ + ε ≤ entropicContraction (Pε ε) π :=
        ((hasGeometricContraction_iff_le_ollivierCurvature hpair hPε _).mp hPε_GC).trans hcurv
      exact (hasEntropicContraction_iff_le_entropicContraction hPε hPε_stat hπ hπ_pos _).mpr hle_k
    intro μ hμ
    have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        relEntropy (μ ᵥ* Pε ε) π ≤ (1 - κ) * relEntropy μ π := fun ε hε ↦ by
      have h1 := hε_ec ε hε μ hμ
      have hfac : 1 - ((1 - ε) * κ + ε) ≤ 1 - κ := by nlinarith [hε.1, sub_nonneg.mpr hκ]
      exact h1.trans (mul_le_mul_of_nonneg_right hfac (relEntropy_nonneg hμ hπ hπ_pos))
    have htend_vec : Tendsto (fun ε : ℝ ↦ μ ᵥ* Pε ε) (𝓝[>] 0) (𝓝 (μ ᵥ* P)) := by
      refine tendsto_pi_nhds.mpr fun y ↦ ?_
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
      have hsum : (fun ε : ℝ ↦ (μ ᵥ* Pε ε) y) =
          fun ε : ℝ ↦ ∑ x : X, μ x * ((1 - ε) * P x y + ε * π y) := rfl
      rw [hsum]
      have hlim : Tendsto (fun ε : ℝ ↦ ∑ x : X, μ x * ((1 - ε) * P x y + ε * π y))
          (𝓝[>] 0) (𝓝 (∑ x : X, μ x * ((1 - (0 : ℝ)) * P x y + 0 * π y))) :=
        tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_const_nhds.mul
          (((tendsto_const_nhds.sub hid).mul tendsto_const_nhds).add (hid.mul tendsto_const_nhds))
      simpa [Matrix.vecMul, dotProduct] using hlim
    have htend_H : Tendsto (fun ε : ℝ ↦ relEntropy (μ ᵥ* Pε ε) π) (𝓝[>] 0)
        (𝓝 (relEntropy (μ ᵥ* P) π)) :=
      (continuous_relEntropy fun x ↦ (hπ_pos x).ne').continuousAt.tendsto.comp htend_vec
    exact le_of_tendsto htend_H
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ hbound ε hε)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro μ hμ
    have hμ_eq : μ = π := funext fun x ↦ by
      have h1 : ∀ y : X, y = x := fun y ↦ Subsingleton.elim y x
      have hs := hμ.sum_eq_one.trans hπ.sum_eq_one.symm
      simpa [Finset.sum_eq_single x (fun y _ hy ↦ absurd (h1 y) hy)] using hs
    rw [hμ_eq, (isStationaryMeasure_iff P π).mp hstat, relEntropy_self, mul_zero]

/-- On a nontrivial finite metric space, non-negative sectional curvature of $P^\star$ implies
$\kappa(P) \le \alpha(P)$. -/
theorem ollivierCurvature_le_entropicContraction [Fintype X] [Nontrivial X]
    [MetricSpace X] {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hSec : HasNonnegSectionalCurvature (adjointMatrix P π)) :
    ollivierCurvature P ≤ entropicContraction P π :=
  (hasEntropicContraction_iff_le_entropicContraction hP hstat hπ hπ_pos _).mp
    (hasEntropicContraction_of_hasGeometricContraction hP hstat hπ hπ_pos hSec
      (hasGeometricContraction_ollivierCurvature hP))

/-- Main theorem specialized to an irreducible stochastic matrix $P$ and its canonical stationary
distribution `P.stationaryDist`. -/
theorem hasEntropicContraction_of_isIrreducible [Fintype X] [MetricSpace X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hSec : HasNonnegSectionalCurvature (adjointMatrix P P.stationaryDist)) {κ : ℝ}
    (hGC : HasGeometricContraction P κ) :
    HasEntropicContraction P P.stationaryDist κ := by
  intro μ hμ
  have : Nonempty X := hμ.nonempty
  exact hasEntropicContraction_of_hasGeometricContraction hP
    (Matrix.isStationaryMeasure_stationaryDist hP) (Matrix.isProbDist_stationaryDist hIrr)
    (Matrix.stationaryDist_pos hIrr) hSec hGC μ hμ

/-- Main theorem for a continuous-time Markov semigroup $e^{t Q}$ generated by a Markov
generator $Q$ with stationary distribution $\pi > 0$. -/
theorem hasEntropicContraction_exp_smul [Fintype X] [DecidableEq X] [MetricSpace X]
    {Q : Matrix X X ℝ} (hQ : Q.IsMarkovGenerator) {π : X → ℝ} (hπ_stat : π ᵥ* Q = 0)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {t : ℝ} (ht : 0 ≤ t)
    (hSec : HasNonnegSectionalCurvature (adjointMatrix (NormedSpace.exp (t • Q)) π))
    {κ : ℝ} (hGC : HasGeometricContraction (NormedSpace.exp (t • Q)) κ) :
    HasEntropicContraction (NormedSpace.exp (t • Q)) π κ :=
  hasEntropicContraction_of_hasGeometricContraction (Matrix.isStochasticMatrix_exp_smul hQ ht)
    ((isStationaryMeasure_iff _ π).mpr (Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ_stat t))
    hπ hπ_pos hSec hGC

/-- Time-varying entropic contraction for the uniformized continuous-time semigroup
$P_t = e^{t (P - I)}$: for every $t \ge 0$, $P_t$ satisfies entropic contraction with rate
$\kappa(P_t)$. -/
theorem hasEntropicContraction_exp_smul_sub_one [Fintype X] [DecidableEq X] [MetricSpace X]
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hSec : HasNonnegSectionalCurvature (adjointMatrix P π)) {t : ℝ} (ht : 0 ≤ t) :
    HasEntropicContraction (NormedSpace.exp (t • (P - 1))) π
      (ollivierCurvature (NormedSpace.exp (t • (P - 1)))) := by
  have hπ_ne : ∀ x, π x ≠ 0 := fun x ↦ (hπ_pos x).ne'
  have hAdj : IsStochasticMatrix (adjointMatrix P π) :=
    isStochasticMatrix_adjointMatrix hP hstat hπ_pos
  have hSec_t : HasNonnegSectionalCurvature (adjointMatrix (NormedSpace.exp (t • (P - 1))) π) := by
    rw [adjointMatrix_exp_smul _ hπ_ne t, adjointMatrix_sub, adjointMatrix_one hπ_ne]
    exact hasNonnegSectionalCurvature_exp_smul_sub_one hAdj hSec ht
  have hPt : IsStochasticMatrix (NormedSpace.exp (t • (P - 1))) :=
    Matrix.isStochasticMatrix_exp_smul hP.isMarkovGenerator_sub_one ht
  exact hasEntropicContraction_exp_smul hP.isMarkovGenerator_sub_one
    hstat.vecMul_sub_one_eq_zero hπ hπ_pos ht hSec_t (hasGeometricContraction_ollivierCurvature hPt)

/-- Modified Log-Sobolev Inequality (`MLSI`): under non-negative sectional curvature of $P^\star$
and geometric contraction of $P$ at rate $\kappa$, the continuous-time semigroup $P_t = e^{t(P-I)}$
satisfies $H(\mu P_t \mid \pi) \le e^{-\kappa t} H(\mu \mid \pi)$ for all $t \ge 0$. -/
theorem relEntropy_exp_smul_sub_one_le_exp [Fintype X] [DecidableEq X] [MetricSpace X]
    {P : Matrix X X ℝ} {π : X → ℝ} {κ : ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hSec : HasNonnegSectionalCurvature (adjointMatrix P π))
    (hGC : HasGeometricContraction P κ) {t : ℝ} (ht : 0 ≤ t) {μ : X → ℝ} (hμ : IsProbDist μ) :
    relEntropy (μ ᵥ* NormedSpace.exp (t • (P - 1))) π ≤
      Real.exp (-κ * t) * relEntropy μ π := by
  by_cases hnt : Nontrivial X
  · have hpair := exists_pair_ne X
    have hκ : κ ≤ ollivierCurvature P :=
      (hasGeometricContraction_iff_le_ollivierCurvature hpair hP κ).mp hGC
    have hTV := hasEntropicContraction_exp_smul_sub_one hP hstat hπ hπ_pos hSec ht μ hμ
    have hexp := one_sub_ollivierCurvature_exp_smul_le hpair hP ht
    have hexp' : Real.exp (-t * ollivierCurvature P) ≤ Real.exp (-κ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hTV.trans (mul_le_mul_of_nonneg_right (hexp.trans hexp') (relEntropy_nonneg hμ hπ hπ_pos))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hμ_eq : μ = π := funext fun x ↦ by
      have h1 : ∀ y : X, y = x := fun y ↦ Subsingleton.elim y x
      have hs := hμ.sum_eq_one.trans hπ.sum_eq_one.symm
      simpa [Finset.sum_eq_single x (fun y _ hy ↦ absurd (h1 y) hy)] using hs
    have hPt_stat : π ᵥ* NormedSpace.exp (t • (P - 1)) = π :=
      Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstat.vecMul_sub_one_eq_zero t
    rw [hμ_eq, hPt_stat, relEntropy_self, mul_zero]

/-- Worst-case pairwise row total-variation distance $\overline{\mathrm{d}}(P) =
\max_{x, y \in X} d_{\mathrm{TV}}(P(x, \cdot), P(y, \cdot))$. -/
noncomputable def maxRowTvDist [Fintype X] [Nonempty X] (P : Matrix X X ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : X × X ↦ tvDistVec (P p.1) (P p.2)

/-- Definitional unfolding of `maxRowTvDist`. -/
lemma maxRowTvDist_def [Fintype X] [Nonempty X] (P : Matrix X X ℝ) :
    maxRowTvDist P =
      Finset.univ.sup' Finset.univ_nonempty fun p : X × X ↦ tvDistVec (P p.1) (P p.2) :=
  rfl

/-- Nonnegativity of `maxRowTvDist`. -/
lemma maxRowTvDist_nonneg [Fintype X] [Nonempty X] (P : Matrix X X ℝ) :
    0 ≤ maxRowTvDist P := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (tvDistVec_nonneg (P x) (P x)).trans
    (Finset.le_sup' (fun p : X × X ↦ tvDistVec (P p.1) (P p.2)) (Finset.mem_univ (x, x)))

/-- Entrywise bound $d_{\mathrm{TV}}(P(x, \cdot), P(y, \cdot)) \le \overline{\mathrm{d}}(P)$. -/
lemma tvDistVec_row_le_maxRowTvDist [Fintype X] [Nonempty X] (P : Matrix X X ℝ) (x y : X) :
    tvDistVec (P x) (P y) ≤ maxRowTvDist P :=
  Finset.le_sup' (fun p : X × X ↦ tvDistVec (P p.1) (P p.2)) (Finset.mem_univ (x, y))

/-- Universal discrete-time total-variation entropy dissipation bound: for any stochastic matrix
$P$ with stationary distribution $\pi > 0$,
$H(\mu P \mid \pi) \le \overline{\mathrm{d}}(P) H(\mu \mid \pi)$. -/
theorem relEntropy_vecMul_le_maxRowTvDist [Fintype X] [Nonempty X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {μ : X → ℝ} (hμ : IsProbDist μ) :
    relEntropy (μ ᵥ* P) π ≤ maxRowTvDist P * relEntropy μ π := by
  classical
  let _ : MetricSpace X :=
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        by_contra hne
        simp [hne] at h }
  have hdist (x y : X) (hxy : x ≠ y) : dist x y = 1 := ite_eq_right hxy
  have hAdj : IsStochasticMatrix (adjointMatrix P π) :=
    isStochasticMatrix_adjointMatrix hP hstat hπ_pos
  have hSec : HasNonnegSectionalCurvature (adjointMatrix P π) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      refine ⟨Matrix.diagonal (adjointMatrix P π x),
        isCouplingMatrix_diagonal (fun z ↦ hAdj.nonneg x z), fun x' y' hgt ↦ ?_⟩
      simp only [dist_self, dist_pos] at hgt
      exact Matrix.diagonal_apply_ne (adjointMatrix P π x) hgt
    · refine ⟨Matrix.of fun u v ↦ adjointMatrix P π x u * adjointMatrix P π y v,
        isCouplingMatrix_prod (isProbDist_row hAdj x) (isProbDist_row hAdj y),
        fun x' y' hgt ↦ ?_⟩
      exfalso
      have h1 : dist x' y' ≤ 1 := by
        by_cases h' : x' = y'
        · subst h'; simp
        · rw [hdist x' y' h']
      rw [hdist x y hxy] at hgt
      linarith
  have hGC : HasGeometricContraction P (1 - maxRowTvDist P) := by
    refine (hasGeometricContraction_iff_forall_dirac hP (1 - maxRowTvDist P)).mpr fun x y ↦ ?_
    rw [sub_sub_cancel, wassersteinDist_eq_tvDistVec hdist (isProbDist_row hP x)
      (isProbDist_row hP y)]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [hdist x y hxy, mul_one]
      exact tvDistVec_row_le_maxRowTvDist P x y
  have hEC := hasEntropicContraction_of_hasGeometricContraction hP hstat hπ hπ_pos hSec hGC μ hμ
  simpa [sub_sub_cancel] using hEC

/-- Universal continuous-time total-variation entropy dissipation bound: for any Markov semigroup
$P_t = e^{t Q}$ with stationary distribution $\pi > 0$ and any $t \ge 0$,
$H(\mu P_t \mid \pi) \le \overline{\mathrm{d}}(P_t) H(\mu \mid \pi)$. -/
theorem relEntropy_vecMul_exp_smul_le_maxRowTvDist [Fintype X] [DecidableEq X] [Nonempty X]
    {Q : Matrix X X ℝ} (hQ : Q.IsMarkovGenerator) {π : X → ℝ} (hπ_stat : π ᵥ* Q = 0)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {t : ℝ} (ht : 0 ≤ t) {μ : X → ℝ}
    (hμ : IsProbDist μ) :
    relEntropy (μ ᵥ* NormedSpace.exp (t • Q)) π ≤
      maxRowTvDist (NormedSpace.exp (t • Q)) * relEntropy μ π :=
  relEntropy_vecMul_le_maxRowTvDist (Matrix.isStochasticMatrix_exp_smul hQ ht)
    ((isStationaryMeasure_iff _ π).mpr (Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ_stat t))
    hπ hπ_pos hμ

end MainTheorem

end Papers.arxiv_2401_17148
