module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v2), https://arxiv.org/abs/2402.00501v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Empirical Risk Minimization and the ERM-$f$DR Problem Formulation

This module formalizes Sections II, III-A, and III-B of `arXiv:2402.00501v2`: empirical risk
minimization (ERM), expected empirical risk, Csiszár $f$-divergence with exact consistency bridges
to `InformationTheory.fDiv`, the $Q$-absolutely continuous probability simplex
$\triangle_Q(\mathcal{M})$, and both real-valued and `EReal`-valued ERM-$f$DR objective
functionals, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_00501.EuclideanModelSet`: subsets of $d$-dimensional Euclidean space
  $\mathbb{R}^d$ representing model spaces.
- `Papers.arxiv_2402_00501.empiricalRisk`: empirical risk functional $\mathsf{L}_{\boldsymbol{z}}$
  associated with a hypothesis map, loss function, and dataset, together with nonnegativity and
  zero-loss characterizations (`empiricalRisk_nonneg`, `empiricalRisk_eq_zero_of_forall_eq`,
  `empiricalRisk_eq_zero_iff`).
- `Papers.arxiv_2402_00501.ermSolutionSet`: set $\mathcal{T}(\boldsymbol{z})$ of empirical risk
  minimizers, together with finite-model existence (`ermSolutionSet_nonempty_of_finite`) and
  concrete Euclidean non-existence witnesses (`exists_ermSolutionSet_empty_Ioi`,
  `exists_ermSolutionSet_empty_euclidean`, `exists_ermSolutionSet_empty`,
  `exists_ermSolutionSet_empty_euclideanModelSet`).
- `Papers.arxiv_2402_00501.expectedEmpiricalRisk`: expected empirical risk functional
  $\mathsf{R}_{\boldsymbol{z}}(P) = \int \mathsf{L}_{\boldsymbol{z}}(\theta)\,\mathrm{d}P(\theta)$
  and Radon–Nikodym change-of-measure representations (`expectedEmpiricalRisk_rnDeriv`,
  `expectedEmpiricalRisk_withDensity`).
- `Papers.arxiv_2402_00501.fDivergence`: Radon–Nikodym integral representation of the Csiszár
  $f$-divergence $D_f(P \Vert Q) = \int f(\frac{\mathrm{d}P}{\mathrm{d}Q})\,\mathrm{d}Q$,
  nonnegativity (`fDivergence_nonneg`, `fDivergence_nonneg_of_pos_ae`,
  `fDivergence_nonneg_of_tendsto_zero`), exact consistency bridges with `InformationTheory.fDiv`
  (`ofReal_fDivergence_eq_fDiv`, `fDivergence_eq_toReal_fDiv`,
  `ofReal_fDivergence_eq_fDiv_of_tendsto_zero`, `fDivergence_eq_toReal_fDiv_of_tendsto_zero`), and
  finiteness consequences (`integrable_comp_rnDeriv_of_fDiv_ne_top`,
  `ae_rnDeriv_pos_of_fDiv_ne_top`).
- `Papers.arxiv_2402_00501.acProbSimplex`, `Papers.arxiv_2402_00501.ermFDRObjective`,
  `Papers.arxiv_2402_00501.ermFDRObjectiveFDiv`,
  `Papers.arxiv_2402_00501.ermFDRObjectiveLIntegral`: the $Q$-absolutely continuous probability
  simplex $\triangle_Q(\mathcal{M})$ and the real, `EReal` Bochner, and `EReal` Lebesgue-integral
  ERM-$f$DR objective functionals $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda D_f(P \Vert Q)$.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`:
- Section II (`\label{sec:ERMproblem}`, Eqs. `\label{EqTheDataSet}`–`\label{EqHatTheta}`):
  `EuclideanModelSet`, `empiricalRisk`, `ermSolutionSet`, `ermSolutionSet_nonempty_of_finite`,
  `exists_ermSolutionSet_empty_Ioi`, `exists_ermSolutionSet_empty_euclidean`,
  `exists_ermSolutionSet_empty`, `exists_ermSolutionSet_empty_euclideanModelSet`.
- Section III-A & III-B (`\label{sec:ERMfDR}`, Definition 1 `\label{DefEmpiricalRisk}`, Eq.
  `\label{EqRxy}`, Definition 2 `\label{Def_fDivergence}`, Eq. `\label{EqD_f}`, Eq.
  `\label{DefSetTriangUp}`, Eq. `\label{EqOp_f_ERMRERNormal}`):
  `expectedEmpiricalRisk`, `fDivergence`, `ofReal_fDivergence_eq_fDiv`,
  `fDivergence_eq_toReal_fDiv`, `ofReal_fDivergence_eq_fDiv_of_tendsto_zero`,
  `fDivergence_eq_toReal_fDiv_of_tendsto_zero`, `integrable_comp_rnDeriv_of_fDiv_ne_top`,
  `ae_rnDeriv_pos_of_fDiv_ne_top`, `acProbSimplex`, `ermFDRObjective`, `ermFDRObjectiveFDiv`,
  `ermFDRObjectiveLIntegral`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

/-! ### Section II: Empirical Risk Minimization Problem -/

/-- Type of subsets of $d$-dimensional Euclidean space $\mathbb{R}^d$ representing model spaces
$\mathcal{M} \subseteq \mathbb{R}^d$. -/
@[reducible, expose]
def EuclideanModelSet (d : ℕ) : Type := Set (EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `EuclideanModelSet`. -/
theorem EuclideanModelSet_def (d : ℕ) :
    EuclideanModelSet d = Set (EuclideanSpace ℝ (Fin d)) := by rfl

variable {M X Y : Type*}

/-- Empirical risk
$\mathsf{L}_{\boldsymbol{z}}(\theta) = \frac{1}{n} \sum_{i=1}^n \ell(h(\theta, x_i), y_i)$
induced by a model $\theta \in \mathcal{M}$ under hypothesis map
$h : \mathcal{M} \to \mathcal{X} \to \mathcal{Y}$ and loss function
$\ell : \mathcal{Y} \to \mathcal{Y} \to \mathbb{R}$ on a dataset
$\boldsymbol{z} \in (\mathcal{X} \times \mathcal{Y})^n$. -/
noncomputable def empiricalRisk (h : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (θ : M) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h θ (z i).1) (z i).2

/-- Definitional formula for `empiricalRisk`. -/
theorem empiricalRisk_def (h : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) :
    empiricalRisk h ℓ z = fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h θ (z i).1) (z i).2 := by rfl

/-- Evaluation of `empiricalRisk` at a model $\theta$. -/
@[simp, grind =]
theorem empiricalRisk_apply (h : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (θ : M) :
    empiricalRisk h ℓ z θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h θ (z i).1) (z i).2 := by rfl

/-- If the loss function $\ell$ is nonnegative everywhere, then the empirical risk is nonnegative
for every model $\theta \in \mathcal{M}$. -/
theorem empiricalRisk_nonneg {h : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) (θ : M) :
    0 ≤ empiricalRisk h ℓ z θ := by
  rw [empiricalRisk_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hℓ (h θ (z i).1) (z i).2)

/-- If $\ell(y, y) = 0$ for all $y$ and $\theta$ interpolates every labeled pattern in the dataset
($h(\theta, x_i) = y_i$ for all $i$), then its empirical risk is zero. -/
theorem empiricalRisk_eq_zero_of_forall_eq {h : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {θ : M} (hℓ₀ : ∀ y, ℓ y y = 0)
    (hinterp : ∀ i : Fin n, h θ (z i).1 = (z i).2) :
    empiricalRisk h ℓ z θ = 0 := by
  rw [empiricalRisk_apply, Finset.sum_eq_zero fun i _ ↦ by rw [hinterp i, hℓ₀], mul_zero]

/-- For a nonempty dataset ($n > 0$) and a nonnegative loss function $\ell$, the empirical risk of
$\theta$ vanishes if and only if the per-sample loss vanishes at every data point. -/
theorem empiricalRisk_eq_zero_iff {h : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {θ : M} (hn : 0 < n) (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) :
    empiricalRisk h ℓ z θ = 0 ↔ ∀ i : Fin n, ℓ (h θ (z i).1) (z i).2 = 0 := by
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [empiricalRisk_apply, mul_eq_zero, or_iff_right hn_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hℓ (h θ (z i).1) (z i).2]
  simp

/-- The solution set $\mathcal{T}(\boldsymbol{z}) =
\arg\min_{\theta \in \mathcal{M}} \mathsf{L}_{\boldsymbol{z}}(\theta)$
of the empirical risk minimization problem. -/
def ermSolutionSet (h : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) : Set M :=
  {θ : M | ∀ θ' : M, empiricalRisk h ℓ z θ ≤ empiricalRisk h ℓ z θ'}

/-- Definitional formula for `ermSolutionSet`. -/
theorem ermSolutionSet_def (h : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) :
    ermSolutionSet h ℓ z =
      {θ : M | ∀ θ' : M, empiricalRisk h ℓ z θ ≤ empiricalRisk h ℓ z θ'} := by rfl

/-- Membership characterization for `ermSolutionSet`. -/
@[simp, grind =]
theorem mem_ermSolutionSet_iff {h : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {θ : M} :
    θ ∈ ermSolutionSet h ℓ z ↔
      ∀ θ' : M, empiricalRisk h ℓ z θ ≤ empiricalRisk h ℓ z θ' := by rfl

/-- Any model achieving zero empirical risk under a nonnegative loss function belongs to the ERM
solution set $\mathcal{T}(\boldsymbol{z})$. -/
theorem mem_ermSolutionSet_of_empiricalRisk_eq_zero {h : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {θ : M} (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂)
    (hzero : empiricalRisk h ℓ z θ = 0) :
    θ ∈ ermSolutionSet h ℓ z := by
  rw [mem_ermSolutionSet_iff]
  intro θ'
  rw [hzero]
  exact empiricalRisk_nonneg hℓ θ'

/-- Equivalence between `ermSolutionSet` and the set of global minimizers characterized via
`IsMinOn` on `Set.univ`. -/
theorem ermSolutionSet_eq_On (h : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) :
    ermSolutionSet h ℓ z = {θ : M | IsMinOn (empiricalRisk h ℓ z) Set.univ θ} := by
  ext θ
  simp [IsMinOn, IsMinFilter]

/-- If the model space $\mathcal{M}$ is finite and nonempty, the ERM problem always admits at least
one solution ($|\mathcal{T}(\boldsymbol{z})| > 0$). -/
theorem ermSolutionSet_nonempty_of_finite [Finite M] [Nonempty M]
    (h : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ} (z : Fin n → X × Y) :
    (ermSolutionSet h ℓ z).Nonempty := by
  obtain ⟨θ, _, hmin⟩ := Set.Finite.exists_minimalFor (empiricalRisk h ℓ z) Set.univ
    Set.finite_univ Set.univ_nonempty
  refine ⟨θ, mem_ermSolutionSet_iff.mpr fun θ' ↦ ?_⟩
  exact le_of_not_gt fun hlt ↦ not_le_of_gt hlt (hmin trivial hlt.le)

/-- Concrete witness on the open positive ray $\mathcal{M} = (0, \infty) \subseteq \mathbb{R}$
showing that the ERM solution set $\mathcal{T}(\boldsymbol{z})$ can be empty even for a smooth
nonnegative loss satisfying $\ell(y, y) = 0$: with $h(\theta, x) = x \theta$, squared error loss
$\ell(\hat{y}, y) = (\hat{y} - y)^2$, and dataset $\boldsymbol{z} = ((1, 0))$, the empirical risk
is $\mathsf{L}_{\boldsymbol{z}}(\theta) = \theta^2 > 0$, which has no minimum on $(0, \infty)$. -/
theorem exists_ermSolutionSet_empty_Ioi :
    ∃ (h : Set.Ioi (0 : ℝ) → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (z : Fin 1 → ℝ × ℝ),
      (∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) ∧ (∀ y, ℓ y y = 0) ∧
        ermSolutionSet h ℓ z = ∅ := by
  refine ⟨fun θ x ↦ x * (θ : ℝ), fun y₁ y₂ ↦ (y₁ - y₂) ^ 2, fun _ ↦ (1, 0),
    fun y₁ y₂ ↦ sq_nonneg _, fun y ↦ by simp, ?_⟩
  ext ⟨θ, hθ⟩
  simp only [mem_ermSolutionSet_iff, empiricalRisk_apply, Nat.cast_one, inv_one, one_mul,
    Fin.sum_univ_one, sub_zero, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
  exact ⟨⟨θ / 2, half_pos hθ⟩, by nlinarith [show 0 < θ from hθ]⟩

/-- Concrete witness on the 1-dimensional Euclidean model space $\mathcal{M} = \mathbb{R}^1$
(`EuclideanSpace ℝ (Fin 1)`) showing that the ERM solution set $\mathcal{T}(\boldsymbol{z})$ can
be empty for a nonnegative loss satisfying $\ell(y, y) = 0$: with exponential prediction
$h(\theta, x) = \exp(\theta_0)$, squared loss $\ell(\hat{y}, y) = (\hat{y} - y)^2$, and dataset
$\boldsymbol{z} = ((1, 0))$, the empirical risk $\exp(\theta_0)^2$ is strictly decreasing as
$\theta_0 \to -\infty$ and attains no minimum. -/
theorem exists_ermSolutionSet_empty_euclidean :
    ∃ (h : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (z : Fin 1 → ℝ × ℝ),
      (∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) ∧ (∀ y, ℓ y y = 0) ∧
        ermSolutionSet h ℓ z = ∅ := by
  refine ⟨fun θ _ ↦ Real.exp (θ 0), fun y₁ y₂ ↦ (y₁ - y₂) ^ 2, fun _ ↦ (1, 0),
    fun y₁ y₂ ↦ sq_nonneg _, fun y ↦ by simp, ?_⟩
  ext θ
  simp only [mem_ermSolutionSet_iff, empiricalRisk_apply, Nat.cast_one, inv_one, one_mul,
    Fin.sum_univ_one, sub_zero, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
  have hlt : Real.exp (θ 0 - 1) < Real.exp (θ 0) := Real.exp_lt_exp.mpr (by linarith)
  have hpos : 0 < Real.exp (θ 0 - 1) := Real.exp_pos _
  have heval : (!₂[θ 0 - 1] : EuclideanSpace ℝ (Fin 1)) 0 = θ 0 - 1 := rfl
  exact ⟨!₂[θ 0 - 1], by rw [heval]; nlinarith⟩

/-- Concrete witness on $\mathcal{M} = \mathbb{R}$ showing that the ERM solution set
$\mathcal{T}(\boldsymbol{z})$ can be empty for a nonnegative loss satisfying $\ell(y, y) = 0$. -/
theorem exists_ermSolutionSet_empty :
    ∃ (h : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (z : Fin 1 → ℝ × ℝ),
      (∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) ∧ (∀ y, ℓ y y = 0) ∧
        ermSolutionSet h ℓ z = ∅ := by
  refine ⟨fun θ _ ↦ Real.exp θ, fun y₁ y₂ ↦ (y₁ - y₂) ^ 2, fun _ ↦ (1, 0),
    fun y₁ y₂ ↦ sq_nonneg _, fun y ↦ by simp, ?_⟩
  ext θ
  simp only [mem_ermSolutionSet_iff, empiricalRisk_apply, Nat.cast_one, inv_one, one_mul,
    Fin.sum_univ_one, sub_zero, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
  have hlt : Real.exp (θ - 1) < Real.exp θ := Real.exp_lt_exp.mpr (by linarith)
  have hpos : 0 < Real.exp (θ - 1) := Real.exp_pos _
  exact ⟨θ - 1, by nlinarith⟩

/-- Concrete witness directly on a `EuclideanModelSet 1` subset
$\mathcal{M} = \{\theta \in \mathbb{R}^1 : \theta_0 > 0\}$ showing that the ERM solution set
$\mathcal{T}(\boldsymbol{z})$ can be empty even for a smooth nonnegative loss satisfying
$\ell(y, y) = 0$. -/
theorem exists_ermSolutionSet_empty_euclideanModelSet :
    ∃ (M : EuclideanModelSet 1) (h : ↥M → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (z : Fin 1 → ℝ × ℝ),
      M.Nonempty ∧ (∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) ∧ (∀ y, ℓ y y = 0) ∧
        ermSolutionSet h ℓ z = ∅ := by
  let M : EuclideanModelSet 1 := {θ : EuclideanSpace ℝ (Fin 1) | 0 < θ 0}
  refine ⟨M, fun θ x ↦ x * (θ : EuclideanSpace ℝ (Fin 1)) 0,
    fun y₁ y₂ ↦ (y₁ - y₂) ^ 2, fun _ ↦ (1, 0), ⟨!₂[1], by simp [M]⟩,
    fun y₁ y₂ ↦ sq_nonneg _, fun y ↦ by simp, ?_⟩
  ext ⟨θ, hθ⟩
  simp only [mem_ermSolutionSet_iff, empiricalRisk_apply, Nat.cast_one, inv_one, one_mul,
    Fin.sum_univ_one, sub_zero, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
  have hθ_pos : 0 < θ 0 := hθ
  refine ⟨⟨!₂[θ 0 / 2], half_pos hθ_pos⟩, ?_⟩
  have heval : (!₂[θ 0 / 2] : EuclideanSpace ℝ (Fin 1)) 0 = θ 0 / 2 := rfl
  rw [heval]; nlinarith

/-! ### Section III-A & III-B: Expected Empirical Risk, $f$-Divergence, and ERM-$f$DR Problem -/

variable [MeasurableSpace M]

/-- Expected empirical risk
$\mathsf{R}_{\boldsymbol{z}}(P) = \int \mathsf{L}_{\boldsymbol{z}}(\theta)\,\mathrm{d}P(\theta)$
of a risk function $L : \mathcal{M} \to \mathbb{R}$ under a measure $P$ on $\mathcal{M}$. -/
noncomputable def expectedEmpiricalRisk (L : M → ℝ) (P : Measure M) : ℝ :=
  ∫ θ, L θ ∂P

/-- Definitional formula for `expectedEmpiricalRisk`. -/
theorem expectedEmpiricalRisk_def (L : M → ℝ) :
    expectedEmpiricalRisk L = fun P : Measure M ↦ ∫ θ, L θ ∂P := by rfl

/-- Evaluation of `expectedEmpiricalRisk` at a measure $P$. -/
@[simp, grind =]
theorem expectedEmpiricalRisk_apply (L : M → ℝ) (P : Measure M) :
    expectedEmpiricalRisk L P = ∫ θ, L θ ∂P := by rfl

/-- If the risk function $L$ is nonnegative $P$-almost everywhere, then the expected empirical risk
is nonnegative. -/
theorem expectedEmpiricalRisk_nonneg_of_ae {L : M → ℝ} {P : Measure M}
    (hL : 0 ≤ᵐ[P] L) : 0 ≤ expectedEmpiricalRisk L P :=
  integral_nonneg_of_ae hL

/-- If the risk function $L$ is pointwise nonnegative, then the expected empirical risk is
nonnegative. -/
theorem expectedEmpiricalRisk_nonneg {L : M → ℝ} (hL : ∀ θ, 0 ≤ L θ) (P : Measure M) :
    0 ≤ expectedEmpiricalRisk L P :=
  integral_nonneg hL

/-- When $P$ is absolutely continuous with respect to $Q$, the expected empirical risk under $P$
is the $Q$-integral of $L(\theta)$ weighted by the Radon–Nikodym derivative
$\frac{\mathrm{d}P}{\mathrm{d}Q}(\theta)$. -/
theorem expectedEmpiricalRisk_rnDeriv (L : M → ℝ) {P Q : Measure M}
    [SigmaFinite P] [SigmaFinite Q] (hPQ : P ≪ Q) :
    expectedEmpiricalRisk L P = ∫ θ, L θ * (P.rnDeriv Q θ).toReal ∂Q := by
  rw [expectedEmpiricalRisk_apply]
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P Q hPQ]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv P Q)
    (Measure.rnDeriv_lt_top P Q)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- Expected empirical risk under a measure defined via a nonnegative real density $r$ with respect
to $Q$. -/
theorem expectedEmpiricalRisk_withDensity (L : M → ℝ) (Q : Measure M) {r : M → ℝ}
    (hr_meas : Measurable r) (hr_nonneg : ∀ᵐ θ ∂Q, 0 ≤ r θ) :
    expectedEmpiricalRisk L (Q.withDensity (fun θ ↦ ENNReal.ofReal (r θ))) =
      ∫ θ, L θ * r θ ∂Q := by
  rw [expectedEmpiricalRisk_apply,
    integral_withDensity_eq_integral_toReal_smul hr_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hr_nonneg] with θ hθ
  rw [smul_eq_mul, ENNReal.toReal_ofReal hθ, mul_comm]

/-- Real-valued Radon–Nikodym integral definition of the $f$-divergence
$D_f(P \Vert Q) = \int f\left(\frac{\mathrm{d}P}{\mathrm{d}Q}(\theta)\right)\,\mathrm{d}Q(\theta)$
for measures $P, Q$ on $\mathcal{M}$. -/
noncomputable def fDivergence (f : ℝ → ℝ) (P Q : Measure M) : ℝ :=
  ∫ θ, f (P.rnDeriv Q θ).toReal ∂Q

/-- Definitional formula for `fDivergence`. -/
theorem fDivergence_def (f : ℝ → ℝ) (P Q : Measure M) :
    fDivergence f P Q = ∫ θ, f (P.rnDeriv Q θ).toReal ∂Q := by rfl

/-- Evaluation of `fDivergence` at `(P, Q)`. -/
@[simp, grind =]
theorem fDivergence_apply (f : ℝ → ℝ) (P Q : Measure M) :
    fDivergence f P Q = ∫ θ, f (P.rnDeriv Q θ).toReal ∂Q := by rfl

/-- For any $\sigma$-finite measure $Q$ and any generator $f$ with $f(1) = 0$, the self-divergence
$D_f(Q \Vert Q)$ vanishes. -/
theorem fDivergence_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (Q : Measure M) [SigmaFinite Q] :
    fDivergence f Q Q = 0 := by
  rw [fDivergence_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Q.rnDeriv_self] with θ hθ
  simp [hθ, hf1]

private lemma integrable_and_integral_subgrad_rnDeriv_eq_zero (a : ℝ) {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    Integrable (fun θ ↦ a * ((P.rnDeriv Q θ).toReal - 1)) Q ∧
      ∫ θ, a * ((P.rnDeriv Q θ).toReal - 1) ∂Q = 0 := by
  have hrn_int : Integrable (fun θ ↦ (P.rnDeriv Q θ).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  refine ⟨(hrn_int.sub (integrable_const 1)).const_mul a, ?_⟩
  rw [integral_const_mul, integral_sub hrn_int (integrable_const 1),
    Measure.integral_toReal_rnDeriv hPQ, integral_const]
  simp [Measure.real]

private lemma fDivSubgrad_spec_zero_of_tendsto {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    InformationTheory.fDivSubgrad f * (0 - 1) ≤ f 0 := by
  have hc : Continuous (fun t : ℝ ↦ InformationTheory.fDivSubgrad f * (t - 1)) := by fun_prop
  refine le_of_tendsto_of_tendsto
    ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hcont0
    (eventually_nhdsWithin_of_forall fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht)

private lemma fDivSubgrad_spec_nonneg_of_tendsto {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.fDivSubgrad f * (t - 1) ≤ f t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact fDivSubgrad_spec_zero_of_tendsto hf hf1 hcont0
  · exact InformationTheory.fDivSubgrad_spec hf hf1 hpos

private lemma fDivSubgrad_spec_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.fDivSubgrad f * (t - 1) ≤ f t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hsl := hf.slope_le_leftDeriv_of_mem_interior (Set.mem_Ici.mpr le_rfl) (by simp)
      zero_lt_one
    have hsub_eq : InformationTheory.fDivSubgrad f = derivWithin f (Set.Iio 1) 1 := by
      rw [InformationTheory.fDivSubgrad_def,
        (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).leftDeriv_eq_sSup_slope_of_mem_interior
          (by simp)]
      change sSup _ = sSup (slope f 1 '' Set.Ioo (0 : ℝ) 1)
      congr 2; ext u
      rw [slope_def_field, show f u - f 1 = -(f 1 - f u) by ring,
        show u - 1 = -(1 - u) by ring, neg_div_neg_eq]
    rw [← hsub_eq, slope_def_field, hf1] at hsl
    linarith
  · exact InformationTheory.fDivSubgrad_spec
      (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) hf1 ht_pos

/-- Nonnegativity of `fDivergence` for probability measures $P \ll Q$ when $f$ is convex on
$(0, \infty)$ with $f(1) = 0$ and $\frac{\mathrm{d}P}{\mathrm{d}Q} > 0$ $Q$-almost everywhere. -/
theorem fDivergence_nonneg_of_pos_ae {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hpos : ∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal)
    (hint : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q) :
    0 ≤ fDivergence f P Q := by
  obtain ⟨hlin_int, hlin_zero⟩ :=
    integrable_and_integral_subgrad_rnDeriv_eq_zero (InformationTheory.fDivSubgrad f) hPQ
  have hle : (fun θ ↦ InformationTheory.fDivSubgrad f * ((P.rnDeriv Q θ).toReal - 1)) ≤ᵐ[Q]
      fun θ ↦ f (P.rnDeriv Q θ).toReal := by
    filter_upwards [hpos] with θ hθ using InformationTheory.fDivSubgrad_spec hf hf1 hθ
  have hint_le := integral_mono_ae hlin_int hint hle
  rwa [hlin_zero, ← fDivergence_apply] at hint_le

/-- Nonnegativity of `fDivergence` for probability measures $P \ll Q$ when $f$ is convex on
$[0, \infty)$ with $f(1) = 0$. -/
theorem fDivergence_nonneg {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hint : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q) :
    0 ≤ fDivergence f P Q := by
  obtain ⟨hlin_int, hlin_zero⟩ :=
    integrable_and_integral_subgrad_rnDeriv_eq_zero (InformationTheory.fDivSubgrad f) hPQ
  have hle : (fun θ ↦ InformationTheory.fDivSubgrad f * ((P.rnDeriv Q θ).toReal - 1)) ≤ᵐ[Q]
      fun θ ↦ f (P.rnDeriv Q θ).toReal :=
    Filter.Eventually.of_forall fun θ ↦ fDivSubgrad_spec_Ici hf hf1 ENNReal.toReal_nonneg
  have hint_le := integral_mono_ae hlin_int hint hle
  rwa [hlin_zero, ← fDivergence_apply] at hint_le

/-- Exact bridge from the real Bochner-integral `fDivergence` to the extended-nonnegative Csiszár
$f$-divergence `InformationTheory.fDiv`: when $P \ll Q$, $f$ is convex on $(0, \infty)$ with
$f(1) = 0$, $\frac{\mathrm{d}P}{\mathrm{d}Q} > 0$ $Q$-almost everywhere, and
$f \circ \frac{\mathrm{d}P}{\mathrm{d}Q}$ is $Q$-integrable,
`ENNReal.ofReal (fDivergence f P Q) = InformationTheory.fDiv f P Q`. -/
theorem ofReal_fDivergence_eq_fDiv {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hpos : ∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal)
    (hint : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q) :
    ENNReal.ofReal (fDivergence f P Q) = InformationTheory.fDiv f P Q := by
  set a := InformationTheory.fDivSubgrad f
  obtain ⟨hlin_int, hlin_zero⟩ := integrable_and_integral_subgrad_rnDeriv_eq_zero a hPQ
  have hsub_int :
      Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal - a * ((P.rnDeriv Q θ).toReal - 1)) Q :=
    hint.sub hlin_int
  have hshift_eq : fDivergence f P Q =
      ∫ θ, (f (P.rnDeriv Q θ).toReal - a * ((P.rnDeriv Q θ).toReal - 1)) ∂Q := by
    rw [integral_sub hint hlin_int, hlin_zero, sub_zero, fDivergence_apply]
  have hshift_nonneg : 0 ≤ᵐ[Q]
      fun θ ↦ f (P.rnDeriv Q θ).toReal - a * ((P.rnDeriv Q θ).toReal - 1) := by
    filter_upwards [hpos] with θ hθ
    exact sub_nonneg.mpr (InformationTheory.fDivSubgrad_spec hf hf1 hθ)
  rw [hshift_eq, ofReal_integral_eq_lintegral_ofReal hsub_int hshift_nonneg,
    InformationTheory.fDiv_of_ac f hPQ]
  refine lintegral_congr_ae ?_
  filter_upwards [hpos] with θ hθ
  rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivShifted_of_pos f a hθ]

/-- Real projection of `ofReal_fDivergence_eq_fDiv`: under the same hypotheses,
`fDivergence f P Q = (InformationTheory.fDiv f P Q).toReal`. -/
theorem fDivergence_eq_toReal_fDiv {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hpos : ∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal)
    (hint : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q) :
    fDivergence f P Q = (InformationTheory.fDiv f P Q).toReal := by
  rw [← ofReal_fDivergence_eq_fDiv hPQ hf hf1 hpos hint,
    ENNReal.toReal_ofReal (fDivergence_nonneg_of_pos_ae hPQ hf hf1 hpos hint)]

private lemma fDivShifted_zero_of_tendsto {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    InformationTheory.fDivShifted f (InformationTheory.fDivSubgrad f) 0 =
      ENNReal.ofReal (f 0 - InformationTheory.fDivSubgrad f * (0 - 1)) := by
  set a := InformationTheory.fDivSubgrad f
  have hcont_sh := InformationTheory.continuousOn_fDivShifted hf hf1
    (fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht)
  have ht1 : Tendsto (InformationTheory.fDivShifted f a) (𝓝[>] 0)
      (𝓝 (InformationTheory.fDivShifted f a 0)) :=
    (hcont_sh 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hlin : Tendsto (fun t : ℝ ↦ a * (t - 1)) (𝓝[>] 0) (𝓝 (a * (0 - 1))) :=
    ((Continuous.continuousAt (by fun_prop) (x := (0 : ℝ))).tendsto).mono_left
      nhdsWithin_le_nhds
  have ht2 : Tendsto (InformationTheory.fDivShifted f a) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (f 0 - a * (0 - 1)))) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcont0.sub hlin)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp_def]
    rw [InformationTheory.fDivShifted_of_pos f a ht]
  exact tendsto_nhds_unique ht1 ht2

/-- Nonnegativity of `fDivergence` for probability measures $P \ll Q$ when $f$ is convex on
$(0, \infty)$ with $f(1) = 0$ and continuous from the right at $0$ ($f(t) \to f(0)$ as
$t \downarrow 0$), without requiring $\frac{\mathrm{d}P}{\mathrm{d}Q} > 0$ $Q$-a.e. -/
theorem fDivergence_nonneg_of_tendsto_zero {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hint : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q) :
    0 ≤ fDivergence f P Q := by
  obtain ⟨hlin_int, hlin_zero⟩ :=
    integrable_and_integral_subgrad_rnDeriv_eq_zero (InformationTheory.fDivSubgrad f) hPQ
  have hle : (fun θ ↦ InformationTheory.fDivSubgrad f * ((P.rnDeriv Q θ).toReal - 1)) ≤ᵐ[Q]
      fun θ ↦ f (P.rnDeriv Q θ).toReal :=
    Filter.Eventually.of_forall fun _ ↦
      fDivSubgrad_spec_nonneg_of_tendsto hf hf1 hcont0 ENNReal.toReal_nonneg
  have hint_le := integral_mono_ae hlin_int hint hle
  rwa [hlin_zero, ← fDivergence_apply] at hint_le

/-- Exact bridge from `fDivergence` to `InformationTheory.fDiv` for generators convex on
$(0, \infty)$ with $f(1) = 0$ and right-continuous at $0$, requiring only $P \ll Q$ and
integrability (not $Q$-a.e. positivity of $\frac{\mathrm{d}P}{\mathrm{d}Q}$). -/
theorem ofReal_fDivergence_eq_fDiv_of_tendsto_zero {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hint : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q) :
    ENNReal.ofReal (fDivergence f P Q) = InformationTheory.fDiv f P Q := by
  set a := InformationTheory.fDivSubgrad f
  obtain ⟨hlin_int, hlin_zero⟩ := integrable_and_integral_subgrad_rnDeriv_eq_zero a hPQ
  have hshift_eq : fDivergence f P Q =
      ∫ θ, (f (P.rnDeriv Q θ).toReal - a * ((P.rnDeriv Q θ).toReal - 1)) ∂Q := by
    rw [integral_sub hint hlin_int, hlin_zero, sub_zero, fDivergence_apply]
  have hsub_int :
      Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal - a * ((P.rnDeriv Q θ).toReal - 1)) Q :=
    hint.sub hlin_int
  have hshift_nonneg : 0 ≤ᵐ[Q]
      fun θ ↦ f (P.rnDeriv Q θ).toReal - a * ((P.rnDeriv Q θ).toReal - 1) :=
    Filter.Eventually.of_forall fun _ ↦
      sub_nonneg.mpr (fDivSubgrad_spec_nonneg_of_tendsto hf hf1 hcont0 ENNReal.toReal_nonneg)
  rw [hshift_eq, ofReal_integral_eq_lintegral_ofReal hsub_int hshift_nonneg,
    InformationTheory.fDiv_of_ac f hPQ]
  refine lintegral_congr_ae ?_
  filter_upwards with θ
  by_cases hpos : 0 < (P.rnDeriv Q θ).toReal
  · rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivShifted_of_pos f a hpos]
  · have h0 : (P.rnDeriv Q θ).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
    rw [InformationTheory.fDivIntegrand_def, h0, fDivShifted_zero_of_tendsto hf hf1 hcont0]

/-- Real projection of `ofReal_fDivergence_eq_fDiv_of_tendsto_zero`. -/
theorem fDivergence_eq_toReal_fDiv_of_tendsto_zero {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hint : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q) :
    fDivergence f P Q = (InformationTheory.fDiv f P Q).toReal := by
  rw [← ofReal_fDivergence_eq_fDiv_of_tendsto_zero hPQ hf hf1 hcont0 hint,
    ENNReal.toReal_ofReal (fDivergence_nonneg_of_tendsto_zero hPQ hf hf1 hcont0 hint)]

/-- Finiteness of `InformationTheory.fDiv f P Q` (for $P \ll Q$, $f$ convex on $(0, \infty)$ with
$f(1) = 0$, and either $\frac{\mathrm{d}P}{\mathrm{d}Q} > 0$ $Q$-a.e. or right-continuity at $0$)
implies $Q$-integrability of $f \circ \frac{\mathrm{d}P}{\mathrm{d}Q}$. -/
theorem integrable_comp_rnDeriv_of_fDiv_ne_top {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hpos_or_cont : (∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal) ∨
      Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hfin : InformationTheory.fDiv f P Q ≠ ⊤) :
    Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q := by
  set a := InformationTheory.fDivSubgrad f
  set r : M → ℝ := fun θ ↦ (P.rnDeriv Q θ).toReal
  have hr_meas : Measurable r := (P.measurable_rnDeriv Q).ennreal_toReal
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf.continuousOn_interior
  let f_pos : ℝ → ℝ := fun x ↦ if 0 < x then f x else f 0
  have hf_pos_pos : ∀ {x : ℝ}, 0 < x → f_pos x = f x := fun hx ↦ by
    dsimp [f_pos]
    split_ifs
    rfl
  have hf_pos_zero : f_pos 0 = f 0 := by
    dsimp [f_pos]
    split_ifs <;> rfl
  have hf_pos_meas : Measurable f_pos :=
    hf_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  let g_nn : M → ℝ := fun θ ↦ max 0 (f_pos (r θ) - a * (r θ - 1))
  have hg_meas : Measurable g_nn :=
    measurable_const.max ((hf_pos_meas.comp hr_meas).sub ((hr_meas.sub_const 1).const_mul a))
  have hboth : ∀ᵐ θ ∂Q, f (r θ) - a * (r θ - 1) = g_nn θ ∧
      ENNReal.ofReal (g_nn θ) = InformationTheory.fDivShifted f a (r θ) := by
    have hpos_pt : ∀ {θ : M}, 0 < r θ → f (r θ) - a * (r θ - 1) = g_nn θ ∧
        ENNReal.ofReal (g_nn θ) = InformationTheory.fDivShifted f a (r θ) := by
      intro θ hθ
      have hnn : 0 ≤ f (r θ) - a * (r θ - 1) :=
        sub_nonneg.mpr (InformationTheory.fDivSubgrad_spec hf hf1 hθ)
      have hg : g_nn θ = f (r θ) - a * (r θ - 1) := by
        dsimp only [g_nn]; rw [hf_pos_pos hθ, max_eq_right hnn]
      rw [hg, InformationTheory.fDivShifted_of_pos f a hθ]
      exact ⟨rfl, rfl⟩
    rcases hpos_or_cont with hpos | hcont0
    · exact hpos.mono fun _ hθ ↦ hpos_pt hθ
    · filter_upwards with θ
      by_cases hθ : 0 < r θ
      · exact hpos_pt hθ
      · have h0 : r θ = 0 := le_antisymm (not_lt.mp hθ) ENNReal.toReal_nonneg
        have hnn : 0 ≤ f 0 - a * (0 - 1) :=
          sub_nonneg.mpr (fDivSubgrad_spec_zero_of_tendsto hf hf1 hcont0)
        have hg : g_nn θ = f 0 - a * (0 - 1) := by
          dsimp only [g_nn]; rw [h0, hf_pos_zero, max_eq_right hnn]
        rw [h0, hg, fDivShifted_zero_of_tendsto hf hf1 hcont0]
        exact ⟨rfl, rfl⟩
  have hlin_fin : (∫⁻ θ, ‖g_nn θ‖ₑ ∂Q) < ⊤ := by
    have heq : (fun θ ↦ ‖g_nn θ‖ₑ) = fun θ ↦ ENNReal.ofReal (g_nn θ) := by
      ext θ; exact Real.eNorm_of_nonneg (le_max_left 0 _)
    rw [heq, lintegral_congr_ae (hboth.mono fun _ h ↦ h.2),
      ← InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1
        (fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht) hPQ]
    exact lt_top_iff_ne_top.mpr hfin
  have hg_int : Integrable g_nn Q := ⟨hg_meas.aestronglyMeasurable, hlin_fin⟩
  have hsub_int : Integrable (fun θ ↦ f (r θ) - a * (r θ - 1)) Q :=
    hg_int.congr (hboth.mono fun _ h ↦ h.1.symm)
  convert hsub_int.add (integrable_and_integral_subgrad_rnDeriv_eq_zero a hPQ).1 using 1
  ext θ; dsimp [r]; ring

private lemma fDivShifted_zero_eq_top_of_fDivAtZero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf0 : InformationTheory.fDivAtZero f = ⊤) (a : ℝ) :
    InformationTheory.fDivShifted f a 0 = ⊤ := by
  by_contra hne_top
  set B : ℝ := (InformationTheory.fDivShifted f a 0).toReal
  have ht_f := InformationTheory.tendsto_fDivAtZero hf
  rw [hf0] at ht_f
  have hlin : Tendsto (fun t : ℝ ↦ a * (t - 1)) (𝓝[>] 0) (𝓝 (-a)) := by
    have hc : Continuous (fun t : ℝ ↦ a * (t - 1)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ev₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((max 0 B + 2 - a : ℝ) : EReal) < (f s : EReal) :=
    ht_f (Ioi_mem_nhds (EReal.coe_lt_top _))
  have ev₂ : ∀ᶠ s in 𝓝[>] (0 : ℝ), a * (s - 1) < -a + 1 :=
    hlin (Iio_mem_nhds (by linarith))
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs_mem⟩ :=
    ((ev₁.and ev₂).and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  have hle : ENNReal.ofReal (f s - a * (s - 1)) ≤ InformationTheory.fDivShifted f a 0 := by
    rw [InformationTheory.fDivShifted_of_nonpos f a le_rfl]
    exact le_iSup
      (fun u : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (f u - a * (u - 1))) ⟨s, hs_mem⟩
  have hle_real := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
  have hlt_real : max 0 B + 2 - a < f s := EReal.coe_lt_coe_iff.mp hs₁
  have hB : B ≤ max 0 B := le_max_right 0 B
  linarith

/-- If a generator satisfies `InformationTheory.fDivAtZero f = ⊤` and
`InformationTheory.fDiv f P Q ≠ ⊤` with $P \ll Q$, then $\frac{\mathrm{d}P}{\mathrm{d}Q} > 0$
$Q$-almost everywhere. -/
theorem ae_rnDeriv_pos_of_fDiv_ne_top {f : ℝ → ℝ} {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf0 : InformationTheory.fDivAtZero f = ⊤) (hfin : InformationTheory.fDiv f P Q ≠ ⊤) :
    ∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal := by
  set a := InformationTheory.fDivSubgrad f
  have hsh_top : InformationTheory.fDivShifted f a 0 = ⊤ :=
    fDivShifted_zero_eq_top_of_fDivAtZero hf hf0 a
  have hmeas : AEMeasurable (fun θ ↦ InformationTheory.fDivShifted f a (P.rnDeriv Q θ).toReal) Q :=
    ((InformationTheory.measurable_fDivShifted hf a).comp
      (P.measurable_rnDeriv Q).ennreal_toReal).aemeasurable
  have hlin_lt : ∫⁻ θ, InformationTheory.fDivShifted f a (P.rnDeriv Q θ).toReal ∂Q < ⊤ := by
    rw [← InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1
      (fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht) hPQ]
    exact lt_top_iff_ne_top.mpr hfin
  filter_upwards [ae_lt_top' hmeas hlin_lt.ne] with θ hθ
  by_contra hle
  push Not at hle
  have h0 : (P.rnDeriv Q θ).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
  rw [h0, hsh_top] at hθ
  exact lt_irrefl ⊤ hθ

/-- The set $\triangle_Q(\mathcal{M}) = \{P \in \triangle(\mathcal{M}) : P \ll Q\}$ of probability
measures on $\mathcal{M}$ that are absolutely continuous with respect to $Q$. -/
def acProbSimplex (Q : Measure M) : Set (Measure M) :=
  {P : Measure M | IsProbabilityMeasure P ∧ P ≪ Q}

/-- Definitional formula for `acProbSimplex`. -/
theorem acProbSimplex_def (Q : Measure M) :
    acProbSimplex Q = {P : Measure M | IsProbabilityMeasure P ∧ P ≪ Q} := by rfl

/-- Membership characterization for `acProbSimplex`. -/
@[simp, grind =]
theorem mem_acProbSimplex_iff {Q P : Measure M} :
    P ∈ acProbSimplex Q ↔ IsProbabilityMeasure P ∧ P ≪ Q := by rfl

/-- Any probability measure $Q$ belongs to $\triangle_Q(\mathcal{M})$. -/
theorem self_mem_acProbSimplex (Q : Measure M) [IsProbabilityMeasure Q] :
    Q ∈ acProbSimplex Q :=
  ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩

/-- The ERM-$f$DR objective functional
$\mathsf{R}_{\boldsymbol{z}}(P) + \lambda D_f(P \Vert Q)$ minimized over
$P \in \triangle_Q(\mathcal{M})$. -/
noncomputable def ermFDRObjective (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M)
    (lam : ℝ) (P : Measure M) : ℝ :=
  expectedEmpiricalRisk L P + lam * fDivergence f P Q

/-- Definitional formula for `ermFDRObjective`. -/
theorem ermFDRObjective_def (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M) (lam : ℝ) :
    ermFDRObjective L f Q lam =
      fun P ↦ expectedEmpiricalRisk L P + lam * fDivergence f P Q := by rfl

/-- Evaluation of `ermFDRObjective` at a measure $P$. -/
@[simp, grind =]
theorem ermFDRObjective_apply (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M)
    (lam : ℝ) (P : Measure M) :
    ermFDRObjective L f Q lam P = expectedEmpiricalRisk L P + lam * fDivergence f P Q := by rfl

/-- At the reference measure $P = Q$, the ERM-$f$DR objective equals the expected empirical risk
$\mathsf{R}_{\boldsymbol{z}}(Q)$ whenever $f(1) = 0$. -/
theorem ermFDRObjective_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (L : M → ℝ)
    (Q : Measure M) [SigmaFinite Q] (lam : ℝ) :
    ermFDRObjective L f Q lam Q = expectedEmpiricalRisk L Q := by
  rw [ermFDRObjective_apply, fDivergence_self hf1, mul_zero, add_zero]

/-- Extended-real ERM-$f$DR objective functional
$\mathsf{R}_{\boldsymbol{z}}(P) + \lambda D_f(P \Vert Q) \in [-\infty, +\infty]$ using the
extended-nonnegative Csiszár divergence `InformationTheory.fDiv`, defined for all $P$ without
requiring $a priori$ integrability of $f \circ \frac{\mathrm{d}P}{\mathrm{d}Q}$. -/
noncomputable def ermFDRObjectiveFDiv (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M)
    (lam : ℝ) (P : Measure M) : EReal :=
  (expectedEmpiricalRisk L P : EReal) +
    (lam : EReal) * (InformationTheory.fDiv f P Q : EReal)

/-- Definitional formula for `ermFDRObjectiveFDiv`. -/
theorem ermFDRObjectiveFDiv_def (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M) (lam : ℝ) :
    ermFDRObjectiveFDiv L f Q lam = fun P ↦
      (expectedEmpiricalRisk L P : EReal) +
        (lam : EReal) * (InformationTheory.fDiv f P Q : EReal) := by rfl

/-- Evaluation of `ermFDRObjectiveFDiv` at a measure $P$. -/
@[simp, grind =]
theorem ermFDRObjectiveFDiv_apply (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M)
    (lam : ℝ) (P : Measure M) :
    ermFDRObjectiveFDiv L f Q lam P =
      (expectedEmpiricalRisk L P : EReal) +
        (lam : EReal) * (InformationTheory.fDiv f P Q : EReal) := by rfl

/-- At the reference measure $P = Q$, the extended-real ERM-$f$DR objective equals
`(expectedEmpiricalRisk L Q : EReal)` whenever $f(1) = 0$. -/
theorem ermFDRObjectiveFDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (L : M → ℝ)
    (Q : Measure M) [SigmaFinite Q] (lam : ℝ) :
    ermFDRObjectiveFDiv L f Q lam Q = (expectedEmpiricalRisk L Q : EReal) := by
  rw [ermFDRObjectiveFDiv_apply, InformationTheory.fDiv_self hf1, EReal.coe_ennreal_zero,
    mul_zero, add_zero]

/-- Whenever `ENNReal.ofReal (fDivergence f P Q) = InformationTheory.fDiv f P Q` and
`0 ≤ fDivergence f P Q`, `ermFDRObjectiveFDiv` agrees with the real-valued objective
`ermFDRObjective`. -/
theorem ermFDRObjectiveFDiv_eq_of_fDivergence {L : M → ℝ} {f : ℝ → ℝ} {Q P : Measure M}
    (lam : ℝ) (hnn : 0 ≤ fDivergence f P Q)
    (hfd : ENNReal.ofReal (fDivergence f P Q) = InformationTheory.fDiv f P Q) :
    ermFDRObjectiveFDiv L f Q lam P = (ermFDRObjective L f Q lam P : EReal) := by
  rw [ermFDRObjectiveFDiv_apply, ermFDRObjective_apply, ← hfd, EReal.coe_ennreal_ofReal,
    max_eq_left hnn, ← EReal.coe_mul, ← EReal.coe_add]

/-- Extended-real ERM-$f$DR objective functional using `∫⁻` for nonnegative empirical risks
$L : \mathcal{M} \to [0, \infty)$:
$\int \mathsf{L}_{\boldsymbol{z}}(\theta)\,\mathrm{d}P(\theta) + \lambda D_f(P \Vert Q) \in [0,
+\infty]$, avoiding totalizing non-$P$-integrable nonnegative risks to `0`. -/
noncomputable def ermFDRObjectiveLIntegral (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M)
    (lam : ℝ) (P : Measure M) : EReal :=
  ((∫⁻ θ, ENNReal.ofReal (L θ) ∂P : ℝ≥0∞) : EReal) +
    (lam : EReal) * (InformationTheory.fDiv f P Q : EReal)

/-- Definitional formula for `ermFDRObjectiveLIntegral`. -/
theorem ermFDRObjectiveLIntegral_def (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M) (lam : ℝ) :
    ermFDRObjectiveLIntegral L f Q lam = fun P ↦
      ((∫⁻ θ, ENNReal.ofReal (L θ) ∂P : ℝ≥0∞) : EReal) +
        (lam : EReal) * (InformationTheory.fDiv f P Q : EReal) := by rfl

/-- Evaluation of `ermFDRObjectiveLIntegral` at a measure $P$. -/
@[simp, grind =]
theorem ermFDRObjectiveLIntegral_apply (L : M → ℝ) (f : ℝ → ℝ) (Q : Measure M)
    (lam : ℝ) (P : Measure M) :
    ermFDRObjectiveLIntegral L f Q lam P =
      ((∫⁻ θ, ENNReal.ofReal (L θ) ∂P : ℝ≥0∞) : EReal) +
        (lam : EReal) * (InformationTheory.fDiv f P Q : EReal) := by rfl

/-- At $P = Q$, `ermFDRObjectiveLIntegral` reduces to the Lebesgue integral of
`ENNReal.ofReal ∘ L` whenever $f(1) = 0$. -/
theorem ermFDRObjectiveLIntegral_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (L : M → ℝ)
    (Q : Measure M) [SigmaFinite Q] (lam : ℝ) :
    ermFDRObjectiveLIntegral L f Q lam Q =
      ((∫⁻ θ, ENNReal.ofReal (L θ) ∂Q : ℝ≥0∞) : EReal) := by
  rw [ermFDRObjectiveLIntegral_apply, InformationTheory.fDiv_self hf1, EReal.coe_ennreal_zero,
    mul_zero, add_zero]

/-- At $P = Q$, `ermFDRObjectiveLIntegral` equals `(expectedEmpiricalRisk L Q : EReal)` when
$L$ is $Q$-integrable and $Q$-a.e. nonnegative with $f(1) = 0$. -/
theorem ermFDRObjectiveLIntegral_self_of_integrable {f : ℝ → ℝ} (hf1 : f 1 = 0)
    {L : M → ℝ} {Q : Measure M} [SigmaFinite Q] (lam : ℝ)
    (hLQ : Integrable L Q) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) :
    ermFDRObjectiveLIntegral L f Q lam Q = (expectedEmpiricalRisk L Q : EReal) := by
  rw [ermFDRObjectiveLIntegral_self hf1, ← ofReal_integral_eq_lintegral_ofReal hLQ hL_nonneg,
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hL_nonneg),
    expectedEmpiricalRisk_apply]

/-- Agreement of `ermFDRObjectiveLIntegral` with `ermFDRObjectiveFDiv` for integrable risks. -/
theorem ermFDRObjectiveLIntegral_eq_fDiv {L : M → ℝ} (f : ℝ → ℝ) {Q P : Measure M}
    (lam : ℝ) (hLP : Integrable L P) (hL_nonneg : ∀ᵐ θ ∂P, 0 ≤ L θ) :
    ermFDRObjectiveLIntegral L f Q lam P = ermFDRObjectiveFDiv L f Q lam P := by
  rw [ermFDRObjectiveLIntegral_apply, ermFDRObjectiveFDiv_apply,
    ← ofReal_integral_eq_lintegral_ofReal hLP hL_nonneg, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hL_nonneg), expectedEmpiricalRisk_apply]

/-- Consistency of `ermFDRObjectiveLIntegral` with `ermFDRObjective`. -/
theorem ermFDRObjectiveLIntegral_eq_of_fDivergence {L : M → ℝ} {f : ℝ → ℝ} {Q P : Measure M}
    (lam : ℝ) (hLP : Integrable L P) (hL_nonneg : ∀ᵐ θ ∂P, 0 ≤ L θ)
    (hnn : 0 ≤ fDivergence f P Q)
    (hfd : ENNReal.ofReal (fDivergence f P Q) = InformationTheory.fDiv f P Q) :
    ermFDRObjectiveLIntegral L f Q lam P = (ermFDRObjective L f Q lam P : EReal) := by
  rw [ermFDRObjectiveLIntegral_eq_fDiv f lam hLP hL_nonneg,
    ermFDRObjectiveFDiv_eq_of_fDivergence lam hnn hfd]

/-- For a measurable $P$-a.e. nonnegative non-$P$-integrable risk $L$ and $\lambda \ge 0$,
`ermFDRObjectiveLIntegral L f Q lam P = ⊤`. -/
theorem ermFDRObjectiveLIntegral_eq_top_of_not_integrable {L : M → ℝ} (f : ℝ → ℝ)
    {Q P : Measure M} {lam : ℝ} (hlam : 0 ≤ lam) (hL_meas : Measurable L)
    (hL_nonneg : ∀ᵐ θ ∂P, 0 ≤ L θ) (hnot : ¬ Integrable L P) :
    ermFDRObjectiveLIntegral L f Q lam P = ⊤ := by
  have hfin : ¬ HasFiniteIntegral L P := fun hf ↦ hnot ⟨hL_meas.aestronglyMeasurable, hf⟩
  have hlint_top : (∫⁻ θ, ENNReal.ofReal (L θ) ∂P) = ⊤ := by
    rw [← not_lt_top_iff.mp hfin]
    exact lintegral_congr_ae (hL_nonneg.mono fun _ hθ ↦ (Real.eNorm_of_nonneg hθ).symm)
  rw [ermFDRObjectiveLIntegral_apply, hlint_top, EReal.coe_ennreal_top]
  exact EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
    (mul_nonneg (EReal.coe_nonneg.mpr hlam) (EReal.coe_ennreal_nonneg _)))

end Papers.arxiv_2402_00501
