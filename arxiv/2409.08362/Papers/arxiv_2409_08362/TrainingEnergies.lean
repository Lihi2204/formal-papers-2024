module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v4), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_08362.NeuralNetworkSpaces

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quadrature, Monte-Carlo, and Finite Element Deep Ritz Training Energies

Formalization of Section 1.4 from `DeepRitz_FE.tex`
(`arXiv:2409.08362v4`):

- Deterministic quadrature Deep Ritz training `\E_{Q,h}` (`\eqref{quadrature}`, `\eqref{E_h}`,
  `\eqref{ieE-minimize_NNQ}`), verified on composite midpoint rules over `(0, 1)`.
- Monte-Carlo Deep Ritz training `\E_{N,\omega}` (`\eqref{prob_E}`), unbiased expectation identity
  for i.i.d. `\Omega`-valued samples, and exact identification with `\E(u) / |\Omega|` under uniform
  sampling on bounded domains `\Omega`.
- Piecewise polynomial finite element spaces `\tilde{\S}_h(\Omega)` and `\S_h(\Omega)`
  (`\eqref{Sh_def}`), general Lagrange finite element spaces `LagrangeFESpace` and interpolants
  `I_{\S_h}`, Sobolev `W^{1,2}(\Omega)` and `W^{1,2}_0(\Omega)` embeddings of `I_{\S_h} g`, and the
  `\S_h`-FE-DR training energy `\E_{\S_h}` (`\eqref{E_hFE}`) and minimization problem.

## Main declarations

- Section 1.4.1 (`\eqref{quadrature}`, `\eqref{E_h}`, `\eqref{ieE-minimize_NNQ}`):
  `QuadratureRule`, `quadratureIntegral`, `quadratureDeepRitzEnergy`,
  `IsQuadratureDeepRitzMinimizer`, `midpointQuadrature1D`,
  `abs_integral_sub_quadratureIntegral_midpointQuadrature1D_le`.
- Section 1.4.2 (`\eqref{prob_E}`, `\eqref{ieE-minimize_NNQ}`): `mcDeepRitzEnergy`,
  `IsMCDeepRitzMinimizer`, `IsIIDInDomain`, `expectation_mcDeepRitzEnergy_eq`,
  `expectation_mcDeepRitzEnergy_eq_inv_volume_mul_dirichletEnergy`.
- Section 1.4.3 (`\eqref{Sh_def}`, `\eqref{E_hFE}`, `\eqref{ieE-minimize_NNQ}`):
  `piecewisePolySubmodule`, `piecewisePolyZeroSubmodule`, `LagrangeFESpace`,
  `LagrangeFESpace.interp`, `LagrangeFESpace.interpLM`, `LagrangeFESpace.interpW1p`,
  `LagrangeFESpace.interpW1pLM`, `LagrangeFESpace.interpW1p_mem_w1p0Submodule`,
  `feDeepRitzEnergy`, `feDeepRitzEnergy_eq_setIntegral`, `feDeepRitzEnergy_add`,
  `IsFEDeepRitzMinimizer`.

## Source correspondence

- Section 1.4.1 (`\eqref{quadrature}`, `\eqref{E_h}`, `\eqref{ieE-minimize_NNQ}`):
  `QuadratureRule`, `quadratureIntegral`, `quadratureDeepRitzEnergy`,
  `IsQuadratureDeepRitzMinimizer`, `midpointQuadrature1D`.
- Section 1.4.2 (`\eqref{prob_E}`, `\eqref{ieE-minimize_NNQ}`): `mcDeepRitzEnergy`,
  `IsMCDeepRitzMinimizer`, `IsIIDInDomain`, `expectation_mcDeepRitzEnergy_eq`,
  `expectation_mcDeepRitzEnergy_eq_inv_volume_mul_dirichletEnergy`.
- Section 1.4.3 (`\eqref{Sh_def}`, `\eqref{E_hFE}`, `\eqref{ieE-minimize_NNQ}`):
  `piecewisePolySubmodule`, `piecewisePolyZeroSubmodule`, `LagrangeFESpace`,
  `LagrangeFESpace.interp`, `LagrangeFESpace.interpW1p`, `feDeepRitzEnergy`,
  `IsFEDeepRitzMinimizer`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Deterministic Quadrature Deep Ritz Training (Section 1.4.1) -/

section DeterministicQuadrature

/-- Finite deterministic quadrature rule on `\R^d` consisting of `numPts` nodes and weights. -/
@[ext]
structure QuadratureRule (d numPts : ℕ) where
  /-- Quadrature evaluation points `z \in K_h`. -/
  node : Fin numPts → EuclideanSpace ℝ (Fin d)
  /-- Quadrature weights `w_z`. -/
  weight : Fin numPts → ℝ

namespace QuadratureRule

/-- Nonnegativity of all quadrature weights (`w_z \ge 0`). -/
def IsNonneg {d numPts : ℕ} (Q : QuadratureRule d numPts) : Prop :=
  ∀ i : Fin numPts, 0 ≤ Q.weight i

/-- Characterization of `QuadratureRule.IsNonneg`. -/
lemma isNonneg_iff {d numPts : ℕ} (Q : QuadratureRule d numPts) :
    Q.IsNonneg ↔ ∀ i : Fin numPts, 0 ≤ Q.weight i := Iff.rfl

/-- All quadrature points belong to a domain `\Omega`. -/
def NodesIn {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (Omega : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ i : Fin numPts, Q.node i ∈ Omega

/-- Characterization of `QuadratureRule.NodesIn`. -/
lemma nodesIn_iff {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (Omega : Set (EuclideanSpace ℝ (Fin d))) :
    Q.NodesIn Omega ↔ ∀ i : Fin numPts, Q.node i ∈ Omega := Iff.rfl

end QuadratureRule

/-- Quadrature approximation `\sum_{z \in K_h} w_z g(z)` (`\eqref{quadrature}`). -/
def quadratureIntegral {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin numPts, Q.weight i * g (Q.node i)

/-- Definitional expansion of `quadratureIntegral`. -/
lemma quadratureIntegral_def {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    quadratureIntegral Q g = ∑ i : Fin numPts, Q.weight i * g (Q.node i) := by rfl

/-- Additivity of `quadratureIntegral`. -/
theorem quadratureIntegral_add {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    quadratureIntegral Q (fun x ↦ g₁ x + g₂ x) =
      quadratureIntegral Q g₁ + quadratureIntegral Q g₂ := by
  simp only [quadratureIntegral_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `quadratureIntegral`. -/
theorem quadratureIntegral_smul {d numPts : ℕ} (Q : QuadratureRule d numPts) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    quadratureIntegral Q (fun x ↦ c * g x) = c * quadratureIntegral Q g := by
  simp only [quadratureIntegral_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadrature-discretized Deep Ritz energy `\mathcal{E}_{Q,h}(g)` (`\eqref{E_h}`). -/
noncomputable def quadratureDeepRitzEnergy {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin numPts, Q.weight i * ((1 / 2 : ℝ) * ‖∇ g (Q.node i)‖ ^ 2 - f (Q.node i) * g (Q.node i))

/-- Definitional expansion of `quadratureDeepRitzEnergy`. -/
lemma quadratureDeepRitzEnergy_def {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    quadratureDeepRitzEnergy Q f g =
      ∑ i : Fin numPts, Q.weight i *
        ((1 / 2 : ℝ) * ‖∇ g (Q.node i)‖ ^ 2 - f (Q.node i) * g (Q.node i)) := by rfl

/-- Identification of `quadratureDeepRitzEnergy` as `quadratureIntegral` of the energy density. -/
theorem quadratureDeepRitzEnergy_eq_quadratureIntegral {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    quadratureDeepRitzEnergy Q f g =
      quadratureIntegral Q (fun x ↦ (1 / 2 : ℝ) * ‖∇ g x‖ ^ 2 - f x * g x) := by rfl

/-- `Q`-deep-Ritz minimizer of `\mathcal{E}_{Q,h}` over `V` (`\eqref{ieE-minimize_NNQ}`). -/
def IsQuadratureDeepRitzMinimizer {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (V : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (vStar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  vStar ∈ V ∧ IsMinOn (quadratureDeepRitzEnergy Q f) V vStar

/-- Characterization of `IsQuadratureDeepRitzMinimizer`. -/
lemma isQuadratureDeepRitzMinimizer_iff {d numPts : ℕ} (Q : QuadratureRule d numPts)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (V : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (vStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsQuadratureDeepRitzMinimizer Q f V vStar ↔
      vStar ∈ V ∧ IsMinOn (quadratureDeepRitzEnergy Q f) V vStar := Iff.rfl

/-- Composite `N`-panel midpoint quadrature rule on the 1D unit interval `(0, 1)`. -/
noncomputable def midpointQuadrature1D (N : ℕ) : QuadratureRule 1 N where
  node i := WithLp.toLp 2 (fun _ ↦ ((i.1 : ℝ) + 1 / 2) / (N : ℝ))
  weight _ := 1 / (N : ℝ)

@[simp]
theorem midpointQuadrature1D_node (N : ℕ) (i : Fin N) :
    (midpointQuadrature1D N).node i 0 = ((i.1 : ℝ) + 1 / 2) / (N : ℝ) := by rfl

@[simp]
theorem midpointQuadrature1D_weight (N : ℕ) (i : Fin N) :
    (midpointQuadrature1D N).weight i = 1 / (N : ℝ) := by rfl

/-- Every weight of `midpointQuadrature1D N` is nonnegative. -/
theorem isNonneg_midpointQuadrature1D (N : ℕ) : (midpointQuadrature1D N).IsNonneg := fun _ ↦ by
  dsimp only [midpointQuadrature1D]
  positivity

/-- For `N > 0`, every node of `midpointQuadrature1D N` lies in `(0, 1)`. -/
theorem nodesIn_midpointQuadrature1D {N : ℕ} (hN : 0 < N) :
    (midpointQuadrature1D N).NodesIn {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1} := by
  intro i
  change ((i.1 : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hi_lt : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  refine ⟨div_pos (by positivity) hNpos, (div_lt_one hNpos).mpr (by linarith)⟩

/-- On 1D scalar lifts, `quadratureIntegral (midpointQuadrature1D N)` equals
`PaperLib.Quadrature.compositeMidpointSum g 0 1 N`. -/
theorem quadratureIntegral_midpointQuadrature1D (N : ℕ) (g : ℝ → ℝ) :
    quadratureIntegral (midpointQuadrature1D N) (fun x ↦ g (x 0)) =
      PaperLib.Quadrature.compositeMidpointSum g 0 1 N := by
  have hsum : quadratureIntegral (midpointQuadrature1D N) (fun x ↦ g (x 0)) =
      ∑ j ∈ Finset.range N, (1 / (N : ℝ)) * g (((j : ℝ) + 1 / 2) / (N : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hsum, PaperLib.Quadrature.compositeMidpointSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (1 - (0 : ℝ)) / (N : ℝ) = 1 / (N : ℝ) by ring,
    show (0 : ℝ) + ((j : ℝ) + 1 / 2) * (1 / (N : ℝ)) = ((j : ℝ) + 1 / 2) / (N : ℝ) by ring]

/-- `O(N⁻¹)` convergence of the composite midpoint `quadratureIntegral` for `C¹` integrands on
`[0, 1]`. -/
theorem abs_integral_sub_quadratureIntegral_midpointQuadrature1D_le {N : ℕ} (hN : 1 ≤ N)
    {g g' : ℝ → ℝ} (hcont : ContinuousOn g (Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x)
    {M : ℝ} (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, |g' x| ≤ M) :
    |(∫ x in (0 : ℝ)..1, g x) - quadratureIntegral (midpointQuadrature1D N) (fun x ↦ g (x 0))| ≤
      M / (4 * N) := by
  rw [quadratureIntegral_midpointQuadrature1D]
  exact (PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt
    zero_le_one hN hcont hderiv hbound).trans_eq (by ring)

end DeterministicQuadrature

/-! ### 2. Monte-Carlo Quadrature Deep Ritz Training (Section 1.4.2) -/

section MonteCarloQuadrature

/-- Empirical Monte-Carlo Deep Ritz energy `\mathcal{E}_{N,\omega}(g)` (`\eqref{prob_E}`). -/
noncomputable def mcDeepRitzEnergy {d : ℕ} {ΩProb : Type*}
    (X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)) (ω : ΩProb) (N : ℕ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ((1 / 2 : ℝ) * ‖∇ g (X i.1 ω)‖ ^ 2 - f (X i.1 ω) * g (X i.1 ω))

/-- Definitional expansion of `mcDeepRitzEnergy`. -/
lemma mcDeepRitzEnergy_def {d : ℕ} {ΩProb : Type*}
    (X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)) (ω : ΩProb) (N : ℕ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    mcDeepRitzEnergy X ω N f g =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ((1 / 2 : ℝ) * ‖∇ g (X i.1 ω)‖ ^ 2 - f (X i.1 ω) * g (X i.1 ω)) := by
  rfl

/-- `mcDeepRitzEnergy` coincides with `quadratureDeepRitzEnergy` for the empirical point weights
`w_i = 1 / N`. -/
theorem mcDeepRitzEnergy_eq_quadratureDeepRitzEnergy {d : ℕ} {ΩProb : Type*}
    (X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)) (ω : ΩProb) (N : ℕ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    mcDeepRitzEnergy X ω N f g =
      quadratureDeepRitzEnergy
        (⟨fun i ↦ X i.1 ω, fun _ ↦ (N : ℝ)⁻¹⟩ : QuadratureRule d N) f g := by
  rw [mcDeepRitzEnergy_def, quadratureDeepRitzEnergy_def, ← Finset.mul_sum]

/-- Instance-wise Monte-Carlo Deep Ritz minimizer (`\eqref{ieE-minimize_NNQ}`). -/
def IsMCDeepRitzMinimizer {d : ℕ} {ΩProb : Type*}
    (X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)) (ω : ΩProb) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (V : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (vStar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  vStar ∈ V ∧ IsMinOn (mcDeepRitzEnergy X ω N f) V vStar

/-- Characterization of `IsMCDeepRitzMinimizer`. -/
lemma isMCDeepRitzMinimizer_iff {d : ℕ} {ΩProb : Type*}
    (X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)) (ω : ΩProb) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (V : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (vStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMCDeepRitzMinimizer X ω N f V vStar ↔
      vStar ∈ V ∧ IsMinOn (mcDeepRitzEnergy X ω N f) V vStar := Iff.rfl

/-- Collection of i.i.d. `\Omega`-valued random variables `X_0, X_1, \dots` on
`(\Omega_{prob}, P)`. -/
def IsIIDInDomain {d : ℕ} {ΩProb : Type*} [MeasurableSpace ΩProb] (P : Measure ΩProb)
    (Omega : Set (EuclideanSpace ℝ (Fin d))) (X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)) : Prop :=
  ProbabilityTheory.iIndepFun X P ∧
    (∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) ∧
    ∀ (i : ℕ) (ω : ΩProb), X i ω ∈ Omega

/-- Characterization of `IsIIDInDomain`. -/
lemma isIIDInDomain_iff {d : ℕ} {ΩProb : Type*} [MeasurableSpace ΩProb] (P : Measure ΩProb)
    (Omega : Set (EuclideanSpace ℝ (Fin d))) (X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)) :
    IsIIDInDomain P Omega X ↔
      ProbabilityTheory.iIndepFun X P ∧
        (∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) ∧
        ∀ (i : ℕ) (ω : ΩProb), X i ω ∈ Omega := Iff.rfl

/-- For i.i.d. samples and `N > 0`, the expectation of `mcDeepRitzEnergy` equals the single-sample
expectation `\mathbb{E}[\frac12 |\nabla g(X_0)|^2 - f(X_0) g(X_0)]`. -/
theorem expectation_mcDeepRitzEnergy_eq {d : ℕ} {ΩProb : Type*} [MeasurableSpace ΩProb]
    {P : Measure ΩProb} {Omega : Set (EuclideanSpace ℝ (Fin d))}
    {X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)} (hiid : IsIIDInDomain P Omega X)
    {N : ℕ} (hN : 0 < N) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hPhi : AEMeasurable (fun x ↦ (1 / 2 : ℝ) * ‖∇ g x‖ ^ 2 - f x * g x) (Measure.map (X 0) P))
    (hInt0 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖∇ g (X 0 ω)‖ ^ 2 - f (X 0 ω) * g (X 0 ω)) P) :
    ∫ ω, mcDeepRitzEnergy X ω N f g ∂P =
      ∫ ω, ((1 / 2 : ℝ) * ‖∇ g (X 0 ω)‖ ^ 2 - f (X 0 ω) * g (X 0 ω)) ∂P := by
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖∇ g x‖ ^ 2 - f x * g x
  have hId : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (Φ ∘ X i) (Φ ∘ X 0) P P := fun i ↦
    (hiid.2.1 i).comp_of_aemeasurable (by simpa only [(hiid.2.1 i).map_eq] using hPhi)
  have hInt : ∀ i : ℕ, Integrable (fun ω ↦ Φ (X i ω)) P := fun i ↦ (hId i).integrable_iff.mpr hInt0
  simp only [mcDeepRitzEnergy_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hInt i.1]
  have hSum : (∑ i : Fin N, ∫ ω, Φ (X i.1 ω) ∂P) = (N : ℝ) * ∫ ω, Φ (X 0 ω) ∂P := by
    calc ∑ i : Fin N, ∫ ω, Φ (X i.1 ω) ∂P
        = ∑ _ : Fin N, ∫ ω, Φ (X 0 ω) ∂P := Finset.sum_congr rfl fun i _ ↦ (hId i.1).integral_eq
      _ = (N : ℝ) * ∫ ω, Φ (X 0 ω) ∂P := by simp
  rw [hSum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- If the i.i.d. samples are uniformly distributed on a bounded open domain `\Omega`
(`0 < |\Omega|`), and `g` is `C¹`, then `\mathbb{E}[\mathcal{E}_{N,\omega}(g)] =
|\Omega|⁻¹ \mathcal{E}(g)`. -/
theorem expectation_mcDeepRitzEnergy_eq_inv_volume_mul_dirichletEnergy {d : ℕ} {ΩProb : Type*}
    [MeasurableSpace ΩProb] {P : Measure ΩProb} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hVol : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {X : ℕ → ΩProb → EuclideanSpace ℝ (Fin d)}
    (hiid : IsIIDInDomain P (Omega : Set (EuclideanSpace ℝ (Fin d))) X)
    (hLaw : ProbabilityTheory.HasLaw (X 0)
      ((volume (Omega : Set (EuclideanSpace ℝ (Fin d))))⁻¹ •
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) P)
    {N : ℕ} (hN : 0 < N)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {f₀ g : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀Meas : Measurable f₀)
    (hfEq : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] f₀)
    (hg : ContDiff ℝ 1 g) :
    ∫ ω, mcDeepRitzEnergy X ω N f₀ g ∂P =
      (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal⁻¹ *
        dirichletEnergy f (w1pOfContDiff hOmega hg) := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Omega
  let μU : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ωs)⁻¹ • volume.restrict Ωs
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖∇ g x‖ ^ 2 - f₀ x * g x
  have hgradC : Continuous (∇ g) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hg.continuous_fderiv one_ne_zero)
  have hPhiMeas : Measurable Φ :=
    (measurable_const.mul ((hgradC.norm.measurable).pow_const 2)).sub
      (hf₀Meas.mul hg.continuous.measurable)
  have hMemG : MemLp g 2 (volume.restrict Ωs) := ContinuousOn.memLp_restrict_of_subset_isCompact
    (hg.continuous.continuousOn (s := closure Ωs)) hOmega.isCompact_closure
    Omega.isOpen.measurableSet subset_closure 2
  have hMemGrad : MemLp (∇ g) 2 (volume.restrict Ωs) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (hgradC.continuousOn (s := closure Ωs))
      hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 2
  have hInt1 : Integrable (fun x ↦ (1 / 2 : ℝ) * ‖∇ g x‖ ^ 2) (volume.restrict Ωs) :=
    ((memLp_two_iff_integrable_sq_norm hMemGrad.aestronglyMeasurable).mp hMemGrad).const_mul _
  have hInt2 : Integrable (fun x ↦ f₀ x * g x) (volume.restrict Ωs) :=
    ((Lp.memLp f).integrable_mul hMemG).congr (hfEq.mono fun x hx ↦ by simp [hx])
  have hIntPhiU : Integrable Φ μU :=
    (hInt1.sub hInt2).smul_measure (ENNReal.inv_ne_top.mpr hVol.ne')
  have hInt0 : Integrable (fun ω ↦ Φ (X 0 ω)) P := hLaw.integrable_fun_comp hIntPhiU
  rw [expectation_mcDeepRitzEnergy_eq hiid hN hPhiMeas.aemeasurable hInt0,
    show (fun ω ↦ Φ (X 0 ω)) = Φ ∘ X 0 from rfl,
    hLaw.integral_comp hPhiMeas.aestronglyMeasurable, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, dirichletEnergy_eq_setIntegral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hfEq, value_w1pOfContDiff_ae hOmega hg, gradient_w1pOfContDiff_ae hOmega hg] with
    x hfx hvx hgx
  simp only [Φ, ← hfx, hvx, hgx]

end MonteCarloQuadrature

/-! ### 3. Piecewise Polynomial Spaces and Lagrange Finite Element Training (Section 1.4.3) -/

section FiniteElementTraining

/-- Space `\tilde{\S}_h(\Omega)` of continuous piecewise polynomials of degree `\le q`
(`\eqref{Sh_def}`). -/
noncomputable def piecewisePolySubmodule (d : ℕ) (Omega : Set (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (q : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {v | ContinuousOn v (closure Omega) ∧
    ∀ K ∈ cells, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) q, Set.EqOn v p K}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun {_ _} ⟨hc₁, hp₁⟩ ⟨hc₂, hp₂⟩ ↦ ⟨hc₁.add hc₂, fun K hK ↦ by
    obtain ⟨p₁, hp₁Mem, hEq₁⟩ := hp₁ K hK
    obtain ⟨p₂, hp₂Mem, hEq₂⟩ := hp₂ K hK
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁Mem hp₂Mem,
      fun _ hx ↦ congrArg₂ (· + ·) (hEq₁ hx) (hEq₂ hx)⟩⟩
  smul_mem' := fun c {_} ⟨hc, hp⟩ ↦ ⟨continuousOn_const.mul hc, fun K hK ↦ by
    obtain ⟨p, hpMem, hEq⟩ := hp K hK
    exact ⟨c • p, Submodule.smul_mem _ c hpMem, fun _ hx ↦ congrArg (c * ·) (hEq hx)⟩⟩

/-- Characterization of membership in `piecewisePolySubmodule`. -/
@[simp]
theorem mem_piecewisePolySubmodule_iff {d q : ℕ} {Omega : Set (EuclideanSpace ℝ (Fin d))}
    {cells : Set (Set (EuclideanSpace ℝ (Fin d)))} {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ piecewisePolySubmodule d Omega cells q ↔
      ContinuousOn v (closure Omega) ∧
        ∀ K ∈ cells, ∃ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) q, Set.EqOn v p K :=
  Iff.rfl

/-- Monotonicity of `piecewisePolySubmodule` in the polynomial degree `q`. -/
theorem piecewisePolySubmodule_mono (d : ℕ) (Omega : Set (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    Monotone (piecewisePolySubmodule d Omega cells) := fun _ _ hle _ ⟨hc, hp⟩ ↦
  ⟨hc, fun K hK ↦ by
    obtain ⟨p, hpMem, hEq⟩ := hp K hK
    exact ⟨p, Module.polyFunSubmodule_mono hle hpMem, hEq⟩⟩

/-- In dimension `d = 2`, `piecewisePolySubmodule` coincides with
`PaperLib.FiniteElement.TaylorHood.lagrangeFESubmodule`. -/
theorem piecewisePolySubmodule_two_eq_lagrangeFESubmodule
    (D : Set PaperLib.FiniteElement.TaylorHood.Vec2)
    (cells : Set (Set PaperLib.FiniteElement.TaylorHood.Vec2)) (q : ℕ) :
    piecewisePolySubmodule 2 D cells q =
      PaperLib.FiniteElement.TaylorHood.lagrangeFESubmodule D cells q := by
  ext v
  simp [mem_piecewisePolySubmodule_iff,
    PaperLib.FiniteElement.TaylorHood.mem_lagrangeFESubmodule_iff]

/-- Homogeneous finite element space `\S_h(\Omega)` vanishing on `\partial\Omega`
(`\eqref{Sh_def}`). -/
noncomputable def piecewisePolyZeroSubmodule (d : ℕ) (Omega : Set (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (q : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {v | v ∈ piecewisePolySubmodule d Omega cells q ∧ ∀ x ∈ frontier Omega, v x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' := fun {_ _} ⟨hv₁, hz₁⟩ ⟨hv₂, hz₂⟩ ↦
    ⟨Submodule.add_mem _ hv₁ hv₂, fun x hx ↦ by simp [hz₁ x hx, hz₂ x hx]⟩
  smul_mem' := fun c {_} ⟨hv, hz⟩ ↦
    ⟨Submodule.smul_mem _ c hv, fun x hx ↦ by simp [hz x hx]⟩

/-- Characterization of membership in `piecewisePolyZeroSubmodule`. -/
@[simp]
theorem mem_piecewisePolyZeroSubmodule_iff {d q : ℕ} {Omega : Set (EuclideanSpace ℝ (Fin d))}
    {cells : Set (Set (EuclideanSpace ℝ (Fin d)))} {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ piecewisePolyZeroSubmodule d Omega cells q ↔
      v ∈ piecewisePolySubmodule d Omega cells q ∧ ∀ x ∈ frontier Omega, v x = 0 := Iff.rfl

/-- Inclusion `\S_h(\Omega) \le \tilde{\S}_h(\Omega)`. -/
theorem piecewisePolyZeroSubmodule_le (d : ℕ) (Omega : Set (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) (q : ℕ) :
    piecewisePolyZeroSubmodule d Omega cells q ≤ piecewisePolySubmodule d Omega cells q :=
  fun _ hv ↦ hv.1

/-- Finite-dimensional nodal Lagrange finite element space `\S_h` equipped with degrees of freedom
`dofNode` and nodal basis `basis`. -/
@[ext]
structure LagrangeFESpace (d numDof : ℕ) where
  /-- Degrees of freedom (nodal points) `z \in \mathcal{Z}`. -/
  dofNode : Fin numDof → EuclideanSpace ℝ (Fin d)
  /-- Nodal basis functions `\Phi_z` indexed by `z \in \mathcal{Z}`. -/
  basis : Fin numDof → EuclideanSpace ℝ (Fin d) → ℝ

namespace LagrangeFESpace

section Pointwise

variable {d numDof : ℕ}

/-- Kronecker-delta property `\Phi_i(z_j) = \delta_{ij}` of the nodal basis. -/
def IsKronecker (S : LagrangeFESpace d numDof) : Prop :=
  ∀ i j : Fin numDof, S.basis i (S.dofNode j) = if i = j then 1 else 0

/-- Characterization of `LagrangeFESpace.IsKronecker`. -/
lemma isKronecker_iff (S : LagrangeFESpace d numDof) :
    S.IsKronecker ↔ ∀ i j : Fin numDof, S.basis i (S.dofNode j) = if i = j then 1 else 0 :=
  Iff.rfl

/-- Every basis function is continuous on `closure \Omega`. -/
def ContinuousOnClosure (S : LagrangeFESpace d numDof) (Omega : Set (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  ∀ i : Fin numDof, ContinuousOn (S.basis i) (closure Omega)

/-- Characterization of `LagrangeFESpace.ContinuousOnClosure`. -/
lemma continuousOnClosure_iff (S : LagrangeFESpace d numDof)
    (Omega : Set (EuclideanSpace ℝ (Fin d))) :
    S.ContinuousOnClosure Omega ↔ ∀ i : Fin numDof, ContinuousOn (S.basis i) (closure Omega) :=
  Iff.rfl

/-- Homogeneous Dirichlet vanishing of every basis function on `\partial\Omega`. -/
def VanishesOnFrontier (S : LagrangeFESpace d numDof) (Omega : Set (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  ∀ (i : Fin numDof) (x : EuclideanSpace ℝ (Fin d)), x ∈ frontier Omega → S.basis i x = 0

/-- Characterization of `LagrangeFESpace.VanishesOnFrontier`. -/
lemma vanishesOnFrontier_iff (S : LagrangeFESpace d numDof)
    (Omega : Set (EuclideanSpace ℝ (Fin d))) :
    S.VanishesOnFrontier Omega ↔
      ∀ (i : Fin numDof) (x : EuclideanSpace ℝ (Fin d)), x ∈ frontier Omega → S.basis i x = 0 :=
  Iff.rfl

/-- Every basis function is Lipschitz on `s` (e.g., `closure \Omega`). -/
@[expose] def HasLipschitzBasisOn (S : LagrangeFESpace d numDof)
    (s : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ i : Fin numDof, ∃ K : ℝ≥0, LipschitzOnWith K (S.basis i) s

/-- Characterization of `LagrangeFESpace.HasLipschitzBasisOn`. -/
lemma hasLipschitzBasisOn_iff (S : LagrangeFESpace d numDof) (s : Set (EuclideanSpace ℝ (Fin d))) :
    S.HasLipschitzBasisOn s ↔ ∀ i : Fin numDof, ∃ K : ℝ≥0, LipschitzOnWith K (S.basis i) s :=
  Iff.rfl

/-- A basis Lipschitz on `closure Omega` is continuous on `closure Omega`. -/
theorem HasLipschitzBasisOn.continuousOnClosure {S : LagrangeFESpace d numDof}
    {Omega : Set (EuclideanSpace ℝ (Fin d))} (hLip : S.HasLipschitzBasisOn (closure Omega)) :
    S.ContinuousOnClosure Omega := fun i ↦ (hLip i).choose_spec.continuousOn

/-- Span of the nodal basis functions as a linear subspace of `EuclideanSpace ℝ (Fin d) → ℝ`. -/
def space (S : LagrangeFESpace d numDof) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range S.basis)

/-- Definitional expansion of `LagrangeFESpace.space`. -/
lemma space_def (S : LagrangeFESpace d numDof) :
    S.space = Submodule.span ℝ (Set.range S.basis) := by rfl

/-- Every nodal basis function belongs to `S.space`. -/
@[simp]
theorem basis_mem_space (S : LagrangeFESpace d numDof) (i : Fin numDof) :
    S.basis i ∈ S.space := Submodule.subset_span ⟨i, rfl⟩

/-- Lagrange nodal interpolant `(I_{\S_h} u)(x) = \sum_{z \in \mathcal{Z}} u(z) \Phi_z(x)`. -/
def interp (S : LagrangeFESpace d numDof) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin numDof, u (S.dofNode i) * S.basis i x

/-- Definitional expansion of `LagrangeFESpace.interp`. -/
lemma interp_def (S : LagrangeFESpace d numDof) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    S.interp u x = ∑ i : Fin numDof, u (S.dofNode i) * S.basis i x := by rfl

/-- Bundled `ℝ`-linear nodal interpolation operator `I_{\S_h}`. -/
def interpLM (S : LagrangeFESpace d numDof) :
    (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun := S.interp
  map_add' u v := by ext x; simp [interp_def, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext x; simp [interp_def, mul_assoc, Finset.mul_sum]

/-- Pointwise evaluation of `LagrangeFESpace.interpLM`. -/
@[simp]
theorem interpLM_apply (S : LagrangeFESpace d numDof) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : S.interpLM u x = S.interp u x := by rfl

/-- Every nodal interpolant `S.interp u` belongs to `S.space`. -/
theorem interp_mem_space (S : LagrangeFESpace d numDof) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interp u ∈ S.space := by
  have hsum : S.interp u = ∑ i : Fin numDof, u (S.dofNode i) • S.basis i := by
    ext x; simp [interp_def, Finset.sum_apply, Pi.smul_apply]
  rw [hsum]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (S.basis_mem_space i)

/-- Continuity of `S.interp u` on `closure \Omega`. -/
theorem continuousOn_interp {S : LagrangeFESpace d numDof}
    {Omega : Set (EuclideanSpace ℝ (Fin d))} (hcont : S.ContinuousOnClosure Omega)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ContinuousOn (S.interp u) (closure Omega) := by
  rw [show S.interp u = fun x ↦ ∑ i : Fin numDof, u (S.dofNode i) * S.basis i x from rfl]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul (hcont i)

/-- Every nodal interpolant `S.interp u` is Lipschitz on `s` when `S.HasLipschitzBasisOn s`. -/
theorem lipschitzOnWith_interp {S : LagrangeFESpace d numDof}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hLip : S.HasLipschitzBasisOn s)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (S.interp u) s := by
  refine ⟨∑ i : Fin numDof, Real.toNNReal |u (S.dofNode i)| * (hLip i).choose, ?_⟩
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  rw [NNReal.coe_sum, Finset.sum_mul, Real.dist_eq, interp_def, interp_def,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hLip i).choose_spec.dist_le_mul x hx y hy) (abs_nonneg _)

/-- If every basis function vanishes on `\partial \Omega`, so does `S.interp u`. -/
theorem interp_frontier_eq_zero {S : LagrangeFESpace d numDof}
    {Omega : Set (EuclideanSpace ℝ (Fin d))} (hzero : S.VanishesOnFrontier Omega)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Omega) :
    S.interp u x = 0 := by
  rw [interp_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero i x hx, mul_zero]

/-- Nodal exactness `(I_{\S_h} u)(z_j) = u(z_j)` under the Kronecker property. -/
@[simp]
theorem interp_dofNode {S : LagrangeFESpace d numDof} (hK : S.IsKronecker)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin numDof) :
    S.interp u (S.dofNode j) = u (S.dofNode j) := by
  rw [interp_def, Finset.sum_eq_single j]
  · simp [hK j j]
  · intro i _ hij; simp [hK i j, hij]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- Exact reproduction `I_{\S_h} v = v` for every finite element function `v \in \S_h`. -/
theorem interp_eq_self_of_mem_space {S : LagrangeFESpace d numDof} (hK : S.IsKronecker)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ S.space) : S.interp v = v := by
  change S.interpLM v = v
  rw [space_def] at hv
  refine Submodule.span_induction ?_ (by simp) (fun f g _ _ hf hg ↦ by rw [map_add, hf, hg])
    (fun c f _ hf ↦ by rw [map_smul, hf]) hv
  rintro _ ⟨i, rfl⟩
  ext x
  rw [interpLM_apply, interp_def, Finset.sum_eq_single i]
  · simp [hK i i]
  · intro j _ hji; simp [hK i j, hji.symm]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

end Pointwise

section Sobolev

variable {d numDof : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  (S : LagrangeFESpace d numDof)
  (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))

/-- Every nodal basis function embedded in `W^{1,2}(\Omega)` under `HasLipschitzBasisOn`. -/
noncomputable def basisW1p (i : Fin numDof) : TauCeti.W1p volume Omega 2 :=
  w1pOfLipschitzOn hOmega (hLip i).choose_spec

/-- Definitional expansion of `LagrangeFESpace.basisW1p`. -/
lemma basisW1p_def (i : Fin numDof) :
    S.basisW1p hOmega hLip i = w1pOfLipschitzOn hOmega (hLip i).choose_spec := by rfl

/-- Identification of `S.basisW1p` with `w1pOfLipschitzOn` for any explicit Lipschitz bound. -/
theorem basisW1p_eq_w1pOfLipschitzOn {i : Fin numDof} {K : ℝ≥0}
    (hK : LipschitzOnWith K (S.basis i) (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    S.basisW1p hOmega hLip i = w1pOfLipschitzOn hOmega hK :=
  w1pOfLipschitzOn_eq_of_lipschitzOnWith hOmega (hLip i).choose_spec hK

/-- Finite element subspace `\S_h` embedded into `W^{1,2}(\Omega)`. -/
noncomputable def spaceW1p : Submodule ℝ (TauCeti.W1p volume Omega 2) :=
  Submodule.span ℝ (Set.range (S.basisW1p hOmega hLip))

/-- Definitional expansion of `LagrangeFESpace.spaceW1p`. -/
lemma spaceW1p_def :
    S.spaceW1p hOmega hLip = Submodule.span ℝ (Set.range (S.basisW1p hOmega hLip)) := by rfl

/-- Lagrange nodal interpolant `I_{\S_h}(g)` embedded into `W^{1,2}(\Omega)`. -/
noncomputable def interpW1p (g : EuclideanSpace ℝ (Fin d) → ℝ) : TauCeti.W1p volume Omega 2 :=
  ∑ i : Fin numDof, g (S.dofNode i) • S.basisW1p hOmega hLip i

/-- Definitional expansion of `LagrangeFESpace.interpW1p`. -/
lemma interpW1p_def (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interpW1p hOmega hLip g =
      ∑ i : Fin numDof, g (S.dofNode i) • S.basisW1p hOmega hLip i := by rfl

/-- Bundled `ℝ`-linear Sobolev nodal interpolant `(ℝ^d → ℝ) →ₗ[ℝ] W^{1,2}(\Omega)`. -/
noncomputable def interpW1pLM :
    (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] TauCeti.W1p volume Omega 2 where
  toFun := S.interpW1p hOmega hLip
  map_add' g₁ g₂ := by simp only [interpW1p_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [interpW1p_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_smul]

/-- Pointwise evaluation of `LagrangeFESpace.interpW1pLM`. -/
@[simp]
theorem interpW1pLM_apply (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interpW1pLM hOmega hLip g = S.interpW1p hOmega hLip g := by rfl

/-- `S.interpW1p` always lies in `S.spaceW1p`. -/
theorem interpW1p_mem_spaceW1p (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interpW1p hOmega hLip g ∈ S.spaceW1p hOmega hLip := by
  rw [interpW1p_def, spaceW1p_def]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Linearity of the weak gradient on `S.interpW1p`. -/
theorem gradient_interpW1p (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    TauCeti.W1p.gradient (S.interpW1p hOmega hLip g) =
      ∑ i : Fin numDof, g (S.dofNode i) • TauCeti.W1p.gradient (S.basisW1p hOmega hLip i) := by
  rw [interpW1p_def, ← TauCeti.W1p.gradientL_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, TauCeti.W1p.gradientL_apply]

/-- The `W^{1,2}(\Omega)` value of `S.interpW1p hOmega hLip g` agrees almost everywhere on
`\Omega` with `S.interp g`. -/
@[simp]
theorem value_interpW1p_ae (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (TauCeti.W1p.value (S.interpW1p hOmega hLip g) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      S.interp g := by
  have hsum := TauCeti.W1p.value_finsetSum_ae Finset.univ
    (fun i : Fin numDof ↦ g (S.dofNode i) • S.basisW1p hOmega hLip i)
  have hbasis : ∀ i : Fin numDof,
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (g (S.dofNode i) • S.basisW1p hOmega hLip i) x =
          g (S.dofNode i) * S.basis i x := fun i ↦ by
    filter_upwards [TauCeti.W1p.value_smul_ae (g (S.dofNode i)) (S.basisW1p hOmega hLip i),
      value_w1pOfLipschitzOn_ae hOmega (hLip i).choose_spec] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, basisW1p_def, hx2]
  rw [Filter.EventuallyEq]
  filter_upwards [(Filter.eventually_all.mpr hbasis).and hsum] with x ⟨hxB, hxS⟩
  rw [interpW1p_def, hxS, interp_def]
  exact Finset.sum_congr rfl fun i _ ↦ hxB i

/-- Canonical identification of `S.interpW1p` with `w1pOfLipschitzOn` of `S.interp g`. -/
theorem interpW1p_eq_w1pOfLipschitzOn {g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hK : LipschitzOnWith K (S.interp g) (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    S.interpW1p hOmega hLip g = w1pOfLipschitzOn hOmega hK :=
  TauCeti.W1p.ext_value <| Lp.ext <|
    (S.value_interpW1p_ae hOmega hLip g).trans (value_w1pOfLipschitzOn_ae hOmega hK).symm

/-- Every basis function satisfying `VanishesOnFrontier` and `HasLipschitzBasisOn` belongs to
`H^1_0(\Omega)`. -/
theorem basisW1p_mem_w1p0Submodule
    (hzero : S.VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin numDof) :
    S.basisW1p hOmega hLip i ∈ TauCeti.w1p0Submodule volume Omega 2 :=
  w1pOfLipschitzOn_mem_w1p0Submodule hOmega (hLip i).choose_spec (hzero i)

/-- Under homogeneous Dirichlet boundary conditions on `\S_h`, every `S.interpW1p` belongs to
`H^1_0(\Omega)`. -/
theorem interpW1p_mem_w1p0Submodule
    (hzero : S.VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    S.interpW1p hOmega hLip g ∈ TauCeti.w1p0Submodule volume Omega 2 :=
  TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hOmega
    (S.continuousOn_interp hLip.continuousOnClosure g)
    (fun _ hx ↦ S.interp_frontier_eq_zero hzero g hx)
    (S.value_interpW1p_ae hOmega hLip g)

end Sobolev

end LagrangeFESpace

section FiniteElementEnergy

variable {d numDof : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  (S : LagrangeFESpace d numDof)
  (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))

/-- Finite element Deep Ritz energy `\mathcal{E}_{\S_h}(g)` (`\eqref{E_hFE}`):
`\int_\Omega (\frac12 |\nabla I_{\S_h}(g)|^2 - I_{\S_h}(f g)) dx`. -/
noncomputable def feDeepRitzEnergy (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (S.interpW1p hOmega hLip g)‖ ^ 2 -
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.interp (fun y ↦ f y * g y) x

/-- Definitional expansion of `feDeepRitzEnergy`. -/
lemma feDeepRitzEnergy_def (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    feDeepRitzEnergy hOmega S hLip f g =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (S.interpW1p hOmega hLip g)‖ ^ 2 -
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          S.interp (fun y ↦ f y * g y) x := by rfl

/-- Integral representation of `feDeepRitzEnergy` matching `\eqref{E_hFE}` verbatim. -/
theorem feDeepRitzEnergy_eq_setIntegral (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    feDeepRitzEnergy hOmega S hLip f g =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (S.interpW1p hOmega hLip g) x‖ ^ 2 -
          S.interp (fun y ↦ f y * g y) x) := by
  have h1 : Integrable
      (fun x ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (S.interpW1p hOmega hLip g) x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hG : Integrable
        (fun x ↦ ‖TauCeti.W1p.gradient (S.interpW1p hOmega hLip g) x‖ ^ 2)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ)
        (TauCeti.W1p.gradient (S.interpW1p hOmega hLip g))
        (TauCeti.W1p.gradient (S.interpW1p hOmega hLip g))
    exact hG.const_mul _
  have h2 : Integrable (S.interp (fun y ↦ f y * g y))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
      (S.continuousOn_interp hLip.continuousOnClosure _) hOmega.isCompact_closure
      Omega.isOpen.measurableSet subset_closure 1
  rw [feDeepRitzEnergy_def, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← integral_const_mul, integral_sub h1 h2]

/-- Exact quadratic expansion of `feDeepRitzEnergy hOmega S hLip f (u + w)` around `u`. -/
theorem feDeepRitzEnergy_add (f u w : EuclideanSpace ℝ (Fin d) → ℝ) :
    feDeepRitzEnergy hOmega S hLip f (u + w) =
      feDeepRitzEnergy hOmega S hLip f u +
        (⟪TauCeti.W1p.gradient (S.interpW1p hOmega hLip u),
            TauCeti.W1p.gradient (S.interpW1p hOmega hLip w)⟫_ℝ -
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.interp (fun y ↦ f y * w y) x) +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (S.interpW1p hOmega hLip w)‖ ^ 2 := by
  have hInterpW1p : S.interpW1p hOmega hLip (u + w) =
      S.interpW1p hOmega hLip u + S.interpW1p hOmega hLip w :=
    (S.interpW1pLM hOmega hLip).map_add u w
  have hInterpScal : S.interp (fun y ↦ f y * (u + w) y) =
      S.interp (fun y ↦ f y * u y) + S.interp (fun y ↦ f y * w y) := by
    have hmul : (fun y ↦ f y * (u + w) y) = (fun y ↦ f y * u y) + (fun y ↦ f y * w y) := by
      ext y; simp [mul_add]
    rw [hmul]
    exact S.interpLM.map_add _ _
  have hInt : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable (S.interp v) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun v ↦ memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
      (S.continuousOn_interp hLip.continuousOnClosure v) hOmega.isCompact_closure
      Omega.isOpen.measurableSet subset_closure 1
  rw [feDeepRitzEnergy_def, feDeepRitzEnergy_def, hInterpW1p, TauCeti.W1p.gradient_add,
    norm_add_sq_real, hInterpScal]
  simp_rw [Pi.add_apply]
  rw [integral_add (hInt _) (hInt _)]
  ring

/-- `\S_h`-finite element-deep Ritz minimizer of `\mathcal{E}_{\S_h}` over `V`
(`\eqref{ieE-minimize_NNQ}`). -/
def IsFEDeepRitzMinimizer (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (vStar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  vStar ∈ V ∧ IsMinOn (feDeepRitzEnergy hOmega S hLip f) V vStar

/-- Characterization of `IsFEDeepRitzMinimizer`. -/
lemma isFEDeepRitzMinimizer_iff (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (vStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFEDeepRitzMinimizer hOmega S hLip f V vStar ↔
      vStar ∈ V ∧ IsMinOn (feDeepRitzEnergy hOmega S hLip f) V vStar := Iff.rfl

end FiniteElementEnergy

end FiniteElementTraining

end Papers.arxiv_2409_08362
