module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu,
   and Takeshi Hatanaka, "Angle-Aware Coverage with Camera Rotational Motion Control",
   arXiv:2404.13915 (v1), https://arxiv.org/abs/2404.13915. Original paper copyright (c) 2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13915.ImportanceObjective

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Control Barrier Functions and Quadratic Programming Controller Design

Formalization under standard Lean axioms of the control barrier functions (CBFs), extended class
$\mathcal{K}$ comparison functions, affine-constrained QP reformulation, feasibility/uniqueness
guarantees, closed-loop barrier invariance, and printed-formula errata analysis from Zhiyuan Lu,
Muhammad Hanif, Takumi Shimizu, and Takeshi Hatanaka, *Angle-Aware Coverage with Camera Rotational
Motion Control* (`arXiv:2404.13915v1`, Section 3 equations (12)–(18), Remark 2, and Appendix A
equations (20)–(22)):

1. **Extended class $\mathcal{K}$ functions and control barrier candidates $b_{i,I}, b_{i,\phi}$**:
   local and global extended class $\mathcal{K}$ predicates `IsExtendedClassK` and
   `IsGlobalExtendedClassK` (with bridge to `ODE.IsClassK`), coverage-rate barrier `rateBarrier`
   ($b_{i,I} = I_i - \gamma / n$), and vertical gimbal angle barrier `gimbalVertBarrier`
   ($b_{i,\phi} = (\phi_{\max} - \phi_{\min})^2 - (\phi_i - (\phi_{\min} + \phi_{\max})/2)^2$).
2. **Barrier time derivatives and affine QP coefficients**: `rateBarrierGrad`,
   `rateBarrierDrift`, `gimbalVertBarrierGrad`, and `gimbalVertBarrierDrift`, together with
   exact time-derivative formulas `hasDerivAt_rateBarrier` (using local constancy of
   `voronoiCell` under `NoVoronoiBoundary`) and `hasDerivAt_gimbalVertBarrier`.
3. **QP-based controller equivalence, feasibility, unique optimality, and closed-loop guarantees**:
   quadratic objective `qpObjective`, CBF-QP feasible set `cbfQPFeasibleSet`, affine-QP feasible
   set `affineQPFeasibleSet`, constrained minimizer predicate `IsQPMinimizer`, Theorem 3.1
   equivalence `th_qp_form_equiv`, Remark 2 slack-variable feasibility
   `affineQPFeasibleSet_nonempty_of_gimbal`, existence and uniqueness of the QP optimizer
   `existsUnique_isQPMinimizer_affineQP`, forward invariance of `0 ≤ gimbalVertBarrier`, and
   task-rate preservation $\dot{J} \le -\gamma$ under nonpositive total slack.
4. **Benchmark witnesses for printed Theorem 3.1 / Appendix A formula discrepancies**: concrete
   intended-domain witnesses showing that the printed extra factor $h(p_i, q_j)$ in equation (17a)
   (`printedRateBarrierGrad`) and printed sign $+2$ in equations (18a) and (21)
   (`printedGimbalVertBarrierGrad`) differ from the exact barrier gradients.

## Main declarations

* `IsExtendedClassK`, `IsGlobalExtendedClassK`, `IsGlobalExtendedClassK.toODEIsClassK`,
  `isGlobalExtendedClassK_mul_left`
* `rateBarrier`, `sum_rateBarrier_eq`, `gimbalVertBarrier`, `gimbalVertBarrier_nonneg_iff`,
  `gimbalVertBarrier_nonneg_of_mem_Icc`
* `rateBarrierGrad`, `rateBarrierDrift`, `gimbalVertBarrierGrad`, `gimbalVertBarrierDrift`,
  `hasDerivAt_rateBarrier`, `rateBarrier_deriv_add_linear_eq`, `hasDerivAt_gimbalVertBarrier`,
  `gimbalVertBarrier_deriv_add_linear_eq`
* `qpObjective`, `cbfQPFeasibleSet`, `affineQPFeasibleSet`, `IsQPMinimizer`,
  `th_qp_form_feasibleSet_eq`, `th_qp_form_equiv`, `affineQPFeasibleSet_nonempty_of_gimbal`,
  `existsUnique_isQPMinimizer_affineQP`, `gimbalVertBarrier_nonneg_of_cbf`,
  `coverageObjective_rate_le_neg_gamma_of_cbf`
* `printedRateBarrierGrad`, `printedGimbalVertBarrierGrad`,
  `exists_printed_xi1_ne_rateBarrierGrad`, `exists_printed_chi1_ne_gimbalVertBarrierGrad`

## Source correspondence

* Section 3, equations (12)–(14) (`b_{i,I}`, extended class $\mathcal{K}$, `b_{i,\phi}`):
  `rateBarrier`, `IsExtendedClassK`, `IsGlobalExtendedClassK`, `gimbalVertBarrier`.
* Section 3, equation (15) and Remark 2: `qpObjective`,
  `cbfQPFeasibleSet`, `IsQPMinimizer`, `affineQPFeasibleSet_nonempty_of_gimbal`,
  `existsUnique_isQPMinimizer_affineQP`.
* Section 3, Theorem 3.1 and Appendix A
  (`\label{app: theorem_1}`, equations (20)–(22)): `rateBarrierGrad`, `rateBarrierDrift`,
  `gimbalVertBarrierGrad`, `gimbalVertBarrierDrift`, `hasDerivAt_rateBarrier`,
  `hasDerivAt_gimbalVertBarrier`, `th_qp_form_feasibleSet_eq`, `th_qp_form_equiv`.

## Formalization Notes

* Section 3, Theorem 3.1 and Appendix A contain
  three algebraic typos in the printed reformulated constraints, together with an implicit
  differentiability assumption:
  1. Equation (17a) prints $\xi_{1i} := \sum_{j \in \mathcal{V}_i(p)} \delta
     \frac{\partial h(p_i, q_j)}{\partial p_i} h(p_i, q_j) \psi_j$ with an extraneous factor of
     $h(p_i, q_j)$ (`printedRateBarrierGrad`); differentiating $I_i = \sum_{j \in \mathcal{V}_i(p)}
     \delta h(p_i, q_j) \psi_j$ gives `rateBarrierGrad` without that extra factor
     (`exists_printed_xi1_ne_rateBarrierGrad`).
  2. Equation (18a) and Appendix A equation (21) print $+2(\phi_i - (\phi_{\min} + \phi_{\max})/2)$
     in the fourth component (`printedGimbalVertBarrierGrad`) instead of $-2(\phi_i - (\phi_{\min}
     + \phi_{\max})/2)$ (`gimbalVertBarrierGrad`), reversing the sign of $\dot{b}_{i,\phi}$
     (`exists_printed_chi1_ne_gimbalVertBarrierGrad`).
  3. Equation (17b) prints $a\,\delta h(p_i, q_j)$ instead of $a_1\,\delta h(p_i, q_j)$ (`a₁`), and
     Appendix A equations (20)–(21) omit the velocity factor $u_i$ in the gradient inner products.
  4. Differentiating $I_i$ at $p_i$ additionally requires $h(\cdot, q_j)$ to be differentiable at
     $p_i$ for $j \in \mathcal{V}_i(p)$ (guaranteed on `IsRegularObservation`).
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2404_13915

/-! ## 1. Extended Class $\mathcal{K}$ Functions and Control Barrier Candidates -/

section ExtendedClassK

/-- Local extended class $\mathcal{K}$ function $\alpha : (-b, a) \to \mathbb{R}$ ($a, b > 0$):
continuous on `(-b, a)`, strictly increasing on `(-b, a)`, and vanishing at `0`. -/
def IsExtendedClassK (a b : ℝ) (α : ℝ → ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ContinuousOn α (Ioo (-b) a) ∧ StrictMonoOn α (Ioo (-b) a) ∧ α 0 = 0

theorem isExtendedClassK_def (a b : ℝ) (α : ℝ → ℝ) :
    IsExtendedClassK a b α =
      (0 < a ∧ 0 < b ∧ ContinuousOn α (Ioo (-b) a) ∧ StrictMonoOn α (Ioo (-b) a) ∧ α 0 = 0) :=
  rfl

@[simp, grind =] theorem isExtendedClassK_iff {a b : ℝ} {α : ℝ → ℝ} :
    IsExtendedClassK a b α ↔
      0 < a ∧ 0 < b ∧ ContinuousOn α (Ioo (-b) a) ∧ StrictMonoOn α (Ioo (-b) a) ∧ α 0 = 0 :=
  Iff.rfl

/-- Global extended class $\mathcal{K}$ function $\alpha : \mathbb{R} \to \mathbb{R}$:
continuous, strictly increasing on $\mathbb{R}$, and vanishing at `0`. -/
def IsGlobalExtendedClassK (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ StrictMono α ∧ α 0 = 0

theorem isGlobalExtendedClassK_def (α : ℝ → ℝ) :
    IsGlobalExtendedClassK α = (Continuous α ∧ StrictMono α ∧ α 0 = 0) := rfl

@[simp, grind =] theorem isGlobalExtendedClassK_iff {α : ℝ → ℝ} :
    IsGlobalExtendedClassK α ↔ Continuous α ∧ StrictMono α ∧ α 0 = 0 := Iff.rfl

/-- Every global extended class $\mathcal{K}$ function restricts to an extended class $\mathcal{K}$
function on `(-b, a)` for any `a > 0` and `b > 0`. -/
theorem IsGlobalExtendedClassK.toIsExtendedClassK {α : ℝ → ℝ} (hα : IsGlobalExtendedClassK α)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsExtendedClassK a b α :=
  ⟨ha, hb, hα.1.continuousOn, hα.2.1.strictMonoOn _, hα.2.2⟩

/-- Every global extended class $\mathcal{K}$ function restricts on `[0, ∞)` to `ODE.IsClassK`. -/
theorem IsGlobalExtendedClassK.toODEIsClassK {α : ℝ → ℝ} (hα : IsGlobalExtendedClassK α) :
    ODE.IsClassK α :=
  ⟨hα.1.continuousOn, hα.2.2, hα.2.1.strictMonoOn _⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) are global extended class $\mathcal{K}$
functions. -/
theorem isGlobalExtendedClassK_mul_left {c : ℝ} (hc : 0 < c) :
    IsGlobalExtendedClassK (fun r ↦ c * r) :=
  ⟨continuous_const.mul continuous_id, fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hc, mul_zero c⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) are extended class $\mathcal{K}$ on `(-b, a)` for
all `a > 0` and `b > 0`. -/
theorem isExtendedClassK_mul_left {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsExtendedClassK a b (fun r ↦ c * r) :=
  (isGlobalExtendedClassK_mul_left hc).toIsExtendedClassK ha hb

end ExtendedClassK

section BarrierDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coverage-rate control barrier candidate $b_{i,I}(p, \psi) := I_i(p, \psi) - \gamma / n$ from
equation (12), where $n = |\mathcal{I}|$ is `Fintype.card ι`. -/
noncomputable def rateBarrier (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ γ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) (i : ι) : ℝ :=
  droneContribution R zc fov σ₁ σ₂ δ p q ψ i - γ / (Fintype.card ι : ℝ)

theorem rateBarrier_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ γ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) (i : ι) :
    rateBarrier R zc fov σ₁ σ₂ δ γ p q ψ i =
      droneContribution R zc fov σ₁ σ₂ δ p q ψ i - γ / (Fintype.card ι : ℝ) := rfl

/-- Summing `rateBarrier` over a nonempty drone team `ι` yields $\sum_i I_i - \gamma$. -/
theorem sum_rateBarrier_eq [Nonempty ι] (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ γ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) :
    ∑ i, rateBarrier R zc fov σ₁ σ₂ δ γ p q ψ i =
      ∑ i, droneContribution R zc fov σ₁ σ₂ δ p q ψ i - γ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [rateBarrier_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hcard]

/-- Whenever every drone satisfies $b_{i,I} \ge 0$ on a nonempty team, the total contribution
$\sum_i I_i$ is at least $\gamma$. -/
theorem gamma_le_sum_droneContribution_of_rateBarrier_nonneg [Nonempty ι]
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ γ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {ψ : κ → ℝ}
    (hb : ∀ i, 0 ≤ rateBarrier R zc fov σ₁ σ₂ δ γ p q ψ i) :
    γ ≤ ∑ i, droneContribution R zc fov σ₁ σ₂ δ p q ψ i := by
  have hsum : 0 ≤ ∑ i, rateBarrier R zc fov σ₁ σ₂ δ γ p q ψ i :=
    Finset.sum_nonneg fun i _ ↦ hb i
  rw [sum_rateBarrier_eq] at hsum
  linarith

end BarrierDefs

/-- Vertical gimbal angle control barrier function
$b_{i,\phi}(p_i) := (\phi_{\max} - \phi_{\min})^2 - (\phi_i - (\phi_{\min} + \phi_{\max})/2)^2$
from equation (13). -/
noncomputable def gimbalVertBarrier (ϕmin ϕmax : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (ϕmax - ϕmin) ^ 2 - (gimbalVert p - (ϕmin + ϕmax) / 2) ^ 2

theorem gimbalVertBarrier_def (ϕmin ϕmax : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    gimbalVertBarrier ϕmin ϕmax p =
      (ϕmax - ϕmin) ^ 2 - (gimbalVert p - (ϕmin + ϕmax) / 2) ^ 2 := rfl

/-- When `ϕmin ≤ ϕmax`, `0 ≤ gimbalVertBarrier ϕmin ϕmax p` is equivalent to `gimbalVert p` lying in
`[(3 * ϕmin - ϕmax) / 2, (3 * ϕmax - ϕmin) / 2]`. -/
theorem gimbalVertBarrier_nonneg_iff {ϕmin ϕmax : ℝ} (h : ϕmin ≤ ϕmax)
    (p : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ gimbalVertBarrier ϕmin ϕmax p ↔
      gimbalVert p ∈ Icc ((3 * ϕmin - ϕmax) / 2) ((3 * ϕmax - ϕmin) / 2) := by
  rw [gimbalVertBarrier_def, sub_nonneg, sq_le_sq, abs_of_nonneg (sub_nonneg.mpr h), abs_le,
    mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Every vertical gimbal angle $\phi_i \in [\phi_{\min}, \phi_{\max}]$ satisfies
$b_{i,\phi}(p_i) \ge 0$. -/
theorem gimbalVertBarrier_nonneg_of_mem_Icc {ϕmin ϕmax : ℝ} {p : EuclideanSpace ℝ (Fin 4)}
    (hp : gimbalVert p ∈ Icc ϕmin ϕmax) : 0 ≤ gimbalVertBarrier ϕmin ϕmax p :=
  (gimbalVertBarrier_nonneg_iff (hp.1.trans hp.2) p).mpr ⟨by linarith [hp.1, hp.2],
    by linarith [hp.1, hp.2]⟩

/-! ## 2. Barrier Time Derivatives and Affine QP Coefficients -/

section AffineCoeffs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Corrected gradient coefficient
$\xi_{1i}^{\mathrm{corr}} := \sum_{j \in \mathcal{V}_i(p)} \delta \nabla_{p_i} h(p_i, q_j) \psi_j$
for $\dot{b}_{i,I}$ (Appendix A equation (20) without the extraneous $h(p_i, q_j)$ factor printed in
equation (17a)). -/
noncomputable def rateBarrierGrad (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) (i : ι) : EuclideanSpace ℝ (Fin 4) :=
  ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
    (δ * ψ j) • gradient (fun p' ↦ coveragePerf (R i) zc fov σ₁ σ₂ p' (q j)) (p i)

/-- Printed vector $\xi_{1i}^{\mathrm{printed}} := \sum_{j \in \mathcal{V}_i(p)} \delta
\nabla_{p_i} h(p_i, q_j) h(p_i, q_j) \psi_j$ from Theorem 3.1 equation (17a). -/
noncomputable def printedRateBarrierGrad (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) (i : ι) : EuclideanSpace ℝ (Fin 4) :=
  ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
    (δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j) •
      gradient (fun p' ↦ coveragePerf (R i) zc fov σ₁ σ₂ p' (q j)) (p i)

/-- Affine drift coefficient
$\xi_{2i} := -\frac{a_1 \gamma}{n} + \sum_{j \in \mathcal{V}_i(p)} (-\delta^2 h(p_i, q_j)^2 + a_1
\delta h(p_i, q_j)) \psi_j$ from equation (17b) (with $a_1$ restored). -/
noncomputable def rateBarrierDrift (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ γ a₁ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) (i : ι) : ℝ :=
  -(a₁ * γ / (Fintype.card ι : ℝ)) +
    ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
      (-(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ^ 2) +
        a₁ * δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j)) * ψ j

theorem rateBarrierGrad_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) (i : ι) :
    rateBarrierGrad R zc fov σ₁ σ₂ δ p q ψ i =
      ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
        (δ * ψ j) • gradient (fun p' ↦ coveragePerf (R i) zc fov σ₁ σ₂ p' (q j)) (p i) := rfl

theorem printedRateBarrierGrad_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) (i : ι) :
    printedRateBarrierGrad R zc fov σ₁ σ₂ δ p q ψ i =
      ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
        (δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j) •
          gradient (fun p' ↦ coveragePerf (R i) zc fov σ₁ σ₂ p' (q j)) (p i) := rfl

theorem rateBarrierDrift_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ γ a₁ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) (i : ι) :
    rateBarrierDrift R zc fov σ₁ σ₂ δ γ a₁ p q ψ i =
      -(a₁ * γ / (Fintype.card ι : ℝ)) +
        ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
          (-(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ^ 2) +
            a₁ * δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j)) * ψ j := rfl

/-- Exact gradient $\chi_{1i}^{\mathrm{corr}} := [0, 0, 0, -2(\phi_i - (\phi_{\min} +
\phi_{\max})/2)]^\top$ of $b_{i,\phi}$ with respect to $p_i$. -/
noncomputable def gimbalVertBarrierGrad (ϕmin ϕmax : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  mkDroneState 0 0 0 (-2 * (gimbalVert p - (ϕmin + ϕmax) / 2))

/-- Printed vector $\chi_{1i}^{\mathrm{printed}} := [0, 0, 0, +2(\phi_i - (\phi_{\min} +
\phi_{\max})/2)]^\top$ from equation (18a) and Appendix A equation (21). -/
noncomputable def printedGimbalVertBarrierGrad (ϕmin ϕmax : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  mkDroneState 0 0 0 (2 * (gimbalVert p - (ϕmin + ϕmax) / 2))

/-- Affine drift term $\chi_{2i} := a_2 b_{i,\phi}(p_i)$ from equation (18b). -/
noncomputable def gimbalVertBarrierDrift (ϕmin ϕmax a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  a₂ * gimbalVertBarrier ϕmin ϕmax p

theorem gimbalVertBarrierGrad_def (ϕmin ϕmax : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    gimbalVertBarrierGrad ϕmin ϕmax p =
      mkDroneState 0 0 0 (-2 * (gimbalVert p - (ϕmin + ϕmax) / 2)) := rfl

theorem printedGimbalVertBarrierGrad_def (ϕmin ϕmax : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    printedGimbalVertBarrierGrad ϕmin ϕmax p =
      mkDroneState 0 0 0 (2 * (gimbalVert p - (ϕmin + ϕmax) / 2)) := rfl

theorem gimbalVertBarrierDrift_def (ϕmin ϕmax a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    gimbalVertBarrierDrift ϕmin ϕmax a₂ p = a₂ * gimbalVertBarrier ϕmin ϕmax p := rfl

end AffineCoeffs

section BarrierDerivatives

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma hasDerivAt_rateBarrier_term
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
    {pi : ℝ → EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    {ψj : ℝ → ℝ} {t : ℝ} {ui : EuclideanSpace ℝ (Fin 4)}
    (hpi : HasDerivAt pi ui t)
    (hreg : IsRegularObservation R zc (pi t) q)
    (hd_psi : HasDerivAt ψj (-δ * coveragePerf R zc fov σ₁ σ₂ (pi t) q * ψj t) t) :
    HasDerivAt (fun s ↦ δ * coveragePerf R zc fov σ₁ σ₂ (pi s) q * ψj s)
      (⟪(δ * ψj t) • gradient (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) (pi t), ui⟫ +
        -(δ ^ 2 * coveragePerf R zc fov σ₁ σ₂ (pi t) q ^ 2) * ψj t) t := by
  have hd_perf : HasDerivAt (fun s ↦ coveragePerf R zc fov σ₁ σ₂ (pi s) q)
      ⟪gradient (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' q) (pi t), ui⟫ t := by
    have hg := hasGradientAt_iff_hasFDerivAt.mp
      (differentiableAt_coveragePerf fov σ₁ σ₂ hreg).hasGradientAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hg.comp_hasDerivAt t hpi
  refine ((hd_perf.const_mul δ).mul hd_psi).congr_deriv ?_
  rw [real_inner_smul_left]
  ring

omit [Fintype κ] in
private lemma hasDerivAt_rateBarrier_sum
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
    {pi : ℝ → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : ℝ → κ → ℝ} {t : ℝ} {ui : EuclideanSpace ℝ (Fin 4)} (V₀ : Finset κ)
    (hpi : HasDerivAt pi ui t)
    (hreg : ∀ j ∈ V₀, IsRegularObservation R zc (pi t) (q j))
    (hd_psi : ∀ j ∈ V₀, HasDerivAt (fun s ↦ ψ s j)
      (-δ * coveragePerf R zc fov σ₁ σ₂ (pi t) (q j) * ψ t j) t) :
    HasDerivAt (fun s ↦ ∑ j ∈ V₀, δ * coveragePerf R zc fov σ₁ σ₂ (pi s) (q j) * ψ s j)
      (∑ j ∈ V₀,
        (⟪(δ * ψ t j) • gradient (fun p' ↦ coveragePerf R zc fov σ₁ σ₂ p' (q j)) (pi t), ui⟫ +
          -(δ ^ 2 * coveragePerf R zc fov σ₁ σ₂ (pi t) (q j) ^ 2) * ψ t j)) t :=
  HasDerivAt.fun_sum fun j hj ↦ hasDerivAt_rateBarrier_term hpi (hreg j hj) (hd_psi j hj)

/-- **Time derivative of $b_{i,I}$ (Appendix A equation (20))**: when `p` is continuous at `t`,
drone `i` has velocity `u_i`, `ψ` satisfies `IsImportanceTraj`, `NoVoronoiBoundary` holds at
`p t`, no drone collides with any target at `p t`, and `p t i` lies in `IsRegularObservation`
for every $j \in \mathcal{V}_i(p(t))$, the derivative of $s \mapsto b_{i,I}(p(s), \psi(s))$ at `t`
equals $\langle \xi_{1i}^{\mathrm{corr}}, u_i \rangle - \sum_{j \in \mathcal{V}_i(p(t))}
\delta^2 h(p_i(t), q_j)^2 \psi_j(t)$. -/
theorem hasDerivAt_rateBarrier [Nonempty ι]
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ γ : ℝ}
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : ℝ → κ → ℝ} {S : Set ℝ} {t : ℝ} {i : ι} {ui : EuclideanSpace ℝ (Fin 4)}
    (hp_cont : ContinuousAt p t)
    (hpi : HasDerivAt (fun s ↦ p s i) ui t)
    (hψ : IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ S) (ht : t ∈ S)
    (hnb : NoVoronoiBoundary R zc fov σ₁ σ₂ (p t) q)
    (hw : ∀ k j, worldRelVec zc (p t k) (q j) ≠ 0)
    (hreg : ∀ j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i,
      IsRegularObservation (R i) zc (p t i) (q j)) :
    HasDerivAt (fun s ↦ rateBarrier R zc fov σ₁ σ₂ δ γ (p s) q (ψ s) i)
      (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p t) q (ψ t) i, ui⟫ +
        ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i,
          -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p t i) (q j) ^ 2) * ψ t j) t := by
  have hev_cell : ∀ᶠ s in 𝓝 t,
      voronoiCell R zc fov σ₁ σ₂ (p s) q i = voronoiCell R zc fov σ₁ σ₂ (p t) q i := by
    filter_upwards [hp_cont.eventually (eventually_voronoiCell_eq_of_noVoronoiBoundary hnb hw)] with
      s hs
    exact hs.2 i
  have hev_eq :
      (fun s ↦ (∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i,
        δ * coveragePerf (R i) zc fov σ₁ σ₂ (p s i) (q j) * ψ s j) -
        γ / (Fintype.card ι : ℝ)) =ᶠ[𝓝 t]
      (fun s ↦ rateBarrier R zc fov σ₁ σ₂ δ γ (p s) q (ψ s) i) := by
    filter_upwards [hev_cell] with s hs
    simp only [rateBarrier_def, droneContribution_def, hs]
  have hsum :
      HasDerivAt (fun s ↦ ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i,
        δ * coveragePerf (R i) zc fov σ₁ σ₂ (p s i) (q j) * ψ s j)
        (∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i,
          (⟪(δ * ψ t j) • gradient (fun p' ↦ coveragePerf (R i) zc fov σ₁ σ₂ p' (q j)) (p t i),
            ui⟫ +
            -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p t i) (q j) ^ 2) * ψ t j)) t :=
    hasDerivAt_rateBarrier_sum (voronoiCell R zc fov σ₁ σ₂ (p t) q i) hpi hreg
      fun j hj ↦ hasDerivAt_importance_of_mem_voronoiCell hψ ht hj
  have hsub :
      HasDerivAt (fun s ↦ (∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i,
        δ * coveragePerf (R i) zc fov σ₁ σ₂ (p s i) (q j) * ψ s j) -
        γ / (Fintype.card ι : ℝ))
        (∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i,
          (⟪(δ * ψ t j) • gradient (fun p' ↦ coveragePerf (R i) zc fov σ₁ σ₂ p' (q j)) (p t i),
            ui⟫ +
            -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p t i) (q j) ^ 2) * ψ t j)) t :=
    hsum.sub_const (γ / (Fintype.card ι : ℝ))
  refine (hsub.congr_of_eventuallyEq hev_eq.symm).congr_deriv ?_
  rw [Finset.sum_add_distrib, rateBarrierGrad_def, sum_inner]

/-- **Linear CBF-rate identity (Appendix A equations (20) and (22))**: adding $a_1 b_{i,I}$ to
the derivative of $b_{i,I}$ produces $\langle \xi_{1i}^{\mathrm{corr}}, u_i \rangle + \xi_{2i}$. -/
theorem rateBarrier_deriv_add_linear_eq
    (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ δ γ a₁ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ)
    (i : ι) (ui : EuclideanSpace ℝ (Fin 4)) :
    (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ p q ψ i, ui⟫ +
      ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
        -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ^ 2) * ψ j) +
      a₁ * rateBarrier R zc fov σ₁ σ₂ δ γ p q ψ i =
    ⟪rateBarrierGrad R zc fov σ₁ σ₂ δ p q ψ i, ui⟫ +
      rateBarrierDrift R zc fov σ₁ σ₂ δ γ a₁ p q ψ i := by
  simp only [rateBarrier_def, droneContribution_def, rateBarrierDrift_def, mul_sub, Finset.mul_sum]
  rw [← add_sub_assoc, add_assoc, ← Finset.sum_add_distrib]
  have hsum :
      ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
        (-(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ^ 2) * ψ j +
          a₁ * (δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j)) =
      ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
        (-(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ^ 2) +
          a₁ * δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j)) * ψ j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- `gimbalVertBarrier ϕmin ϕmax` has Riesz gradient `gimbalVertBarrierGrad ϕmin ϕmax p` at `p`. -/
theorem hasGradientAt_gimbalVertBarrier (ϕmin ϕmax : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt (gimbalVertBarrier ϕmin ϕmax) (gimbalVertBarrierGrad ϕmin ϕmax p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun x ↦ gimbalVert x - (ϕmin + ϕmax) / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) p :=
    (hasFDerivAt_gimbalVert p).sub_const ((ϕmin + ϕmax) / 2)
  have h2 : HasFDerivAt (fun x ↦ (gimbalVert x - (ϕmin + ϕmax) / 2) ^ 2)
      ((2 * (gimbalVert p - (ϕmin + ϕmax) / 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) p := by
    refine (h1.pow 2).congr_fderiv ?_
    ext v; simp
  refine ((hasFDerivAt_const ((ϕmax - ϕmin) ^ 2) p).sub h2).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, gimbalVertBarrierGrad_def, inner_mkDroneState,
    gimbalVert_def]

/-- `gimbalVertBarrier ϕmin ϕmax` is differentiable everywhere on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop] theorem differentiable_gimbalVertBarrier (ϕmin ϕmax : ℝ) :
    Differentiable ℝ (gimbalVertBarrier ϕmin ϕmax) :=
  fun p ↦ (hasGradientAt_gimbalVertBarrier ϕmin ϕmax p).differentiableAt

/-- **Time derivative of $b_{i,\phi}$ (corrected Appendix A equation (21))**: along any 4D
drone-gimbal trajectory with `HasDerivAt p u t`, the derivative of $s \mapsto b_{i,\phi}(p(s))$ at
`t` equals $\langle \chi_{1i}^{\mathrm{corr}}(p(t)), u \rangle$. -/
theorem hasDerivAt_gimbalVertBarrier (ϕmin ϕmax : ℝ)
    {p : ℝ → EuclideanSpace ℝ (Fin 4)} {u : EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hp : HasDerivAt p u t) :
    HasDerivAt (fun s ↦ gimbalVertBarrier ϕmin ϕmax (p s))
      ⟪gimbalVertBarrierGrad ϕmin ϕmax (p t), u⟫ t := by
  have hg := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_gimbalVertBarrier ϕmin ϕmax (p t))
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hg.comp_hasDerivAt t hp

/-- **Linear vertical-barrier identity**: $\langle \chi_{1i}^{\mathrm{corr}}(p), u \rangle +
a_2 b_{i,\phi}(p) = \langle \chi_{1i}^{\mathrm{corr}}(p), u \rangle + \chi_{2i}(p)$. -/
theorem gimbalVertBarrier_deriv_add_linear_eq (ϕmin ϕmax a₂ : ℝ)
    (p u : EuclideanSpace ℝ (Fin 4)) :
    ⟪gimbalVertBarrierGrad ϕmin ϕmax p, u⟫ + a₂ * gimbalVertBarrier ϕmin ϕmax p =
      ⟪gimbalVertBarrierGrad ϕmin ϕmax p, u⟫ + gimbalVertBarrierDrift ϕmin ϕmax a₂ p := rfl

end BarrierDerivatives

/-! ## 3. QP Controller Formulation, Theorem 3.1, Existence, and Safety Guarantees -/

section QPController

/-- Quadratic objective $\epsilon \Vert u_i \Vert^2 + |w_i|^2$ from equations (15a) and (16a). -/
noncomputable def qpObjective (ε : ℝ) (u : EuclideanSpace ℝ (Fin 4)) (w : ℝ) : ℝ :=
  ε * ‖u‖ ^ 2 + |w| ^ 2

theorem qpObjective_def (ε : ℝ) (u : EuclideanSpace ℝ (Fin 4)) (w : ℝ) :
    qpObjective ε u w = ε * ‖u‖ ^ 2 + |w| ^ 2 := rfl

/-- `qpObjective ε u w` equals `ε * ‖u‖ ^ 2 + w ^ 2`. -/
theorem qpObjective_eq_mul_norm_sq (ε : ℝ) (u : EuclideanSpace ℝ (Fin 4)) (w : ℝ) :
    qpObjective ε u w = ε * ‖u‖ ^ 2 + w ^ 2 := by
  rw [qpObjective_def, sq_abs]

/-- `qpObjective ε u w` is nonnegative whenever `0 ≤ ε`. -/
theorem qpObjective_nonneg {ε : ℝ} (hε : 0 ≤ ε) (u : EuclideanSpace ℝ (Fin 4)) (w : ℝ) :
    0 ≤ qpObjective ε u w := by
  rw [qpObjective_eq_mul_norm_sq]; positivity

/-- Feasible set of the CBF-based QP (15b)–(15c) for instantaneous barrier derivatives
`dbI, dbϕ : ℝ⁴ → ℝ`, current barrier values `bI, bϕ : ℝ`, and comparison functions `α₁, α₂`. -/
def cbfQPFeasibleSet (U : Set (EuclideanSpace ℝ (Fin 4)))
    (dbI dbϕ : EuclideanSpace ℝ (Fin 4) → ℝ) (bI bϕ : ℝ) (α₁ α₂ : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 4) × ℝ) :=
  {uw | uw.1 ∈ U ∧ uw.2 ≤ dbI uw.1 + α₁ bI ∧ 0 ≤ dbϕ uw.1 + α₂ bϕ}

theorem cbfQPFeasibleSet_def (U : Set (EuclideanSpace ℝ (Fin 4)))
    (dbI dbϕ : EuclideanSpace ℝ (Fin 4) → ℝ) (bI bϕ : ℝ) (α₁ α₂ : ℝ → ℝ) :
    cbfQPFeasibleSet U dbI dbϕ bI bϕ α₁ α₂ =
      {uw | uw.1 ∈ U ∧ uw.2 ≤ dbI uw.1 + α₁ bI ∧ 0 ≤ dbϕ uw.1 + α₂ bϕ} := rfl

@[simp, grind =] theorem mem_cbfQPFeasibleSet_iff {U : Set (EuclideanSpace ℝ (Fin 4))}
    {dbI dbϕ : EuclideanSpace ℝ (Fin 4) → ℝ} {bI bϕ : ℝ} {α₁ α₂ : ℝ → ℝ}
    {uw : EuclideanSpace ℝ (Fin 4) × ℝ} :
    uw ∈ cbfQPFeasibleSet U dbI dbϕ bI bϕ α₁ α₂ ↔
      uw.1 ∈ U ∧ uw.2 ≤ dbI uw.1 + α₁ bI ∧ 0 ≤ dbϕ uw.1 + α₂ bϕ := Iff.rfl

/-- Feasible set of the affine-reformulated QP (16b)–(16c):
$\xi_{1i}^\top u_i + \xi_{2i} \ge w_i$ and $\chi_{1i}^\top u_i + \chi_{2i} \ge 0$. -/
def affineQPFeasibleSet (U : Set (EuclideanSpace ℝ (Fin 4)))
    (ξ₁ : EuclideanSpace ℝ (Fin 4)) (ξ₂ : ℝ)
    (χ₁ : EuclideanSpace ℝ (Fin 4)) (χ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 4) × ℝ) :=
  {uw | uw.1 ∈ U ∧ uw.2 ≤ ⟪ξ₁, uw.1⟫ + ξ₂ ∧ 0 ≤ ⟪χ₁, uw.1⟫ + χ₂}

theorem affineQPFeasibleSet_def (U : Set (EuclideanSpace ℝ (Fin 4)))
    (ξ₁ : EuclideanSpace ℝ (Fin 4)) (ξ₂ : ℝ)
    (χ₁ : EuclideanSpace ℝ (Fin 4)) (χ₂ : ℝ) :
    affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂ =
      {uw | uw.1 ∈ U ∧ uw.2 ≤ ⟪ξ₁, uw.1⟫ + ξ₂ ∧ 0 ≤ ⟪χ₁, uw.1⟫ + χ₂} := rfl

@[simp, grind =] theorem mem_affineQPFeasibleSet_iff {U : Set (EuclideanSpace ℝ (Fin 4))}
    {ξ₁ : EuclideanSpace ℝ (Fin 4)} {ξ₂ : ℝ} {χ₁ : EuclideanSpace ℝ (Fin 4)} {χ₂ : ℝ}
    {uw : EuclideanSpace ℝ (Fin 4) × ℝ} :
    uw ∈ affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂ ↔
      uw.1 ∈ U ∧ uw.2 ≤ ⟪ξ₁, uw.1⟫ + ξ₂ ∧ 0 ≤ ⟪χ₁, uw.1⟫ + χ₂ := Iff.rfl

/-- Global optimality predicate `(u*, w*) ∈ argmin_{(u, w) ∈ S} (ε ‖u‖² + |w|²)`. -/
def IsQPMinimizer (ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin 4) × ℝ))
    (uwStar : EuclideanSpace ℝ (Fin 4) × ℝ) : Prop :=
  uwStar ∈ S ∧ ∀ uw ∈ S, qpObjective ε uwStar.1 uwStar.2 ≤ qpObjective ε uw.1 uw.2

theorem isQPMinimizer_def (ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin 4) × ℝ))
    (uwStar : EuclideanSpace ℝ (Fin 4) × ℝ) :
    IsQPMinimizer ε S uwStar =
      (uwStar ∈ S ∧ ∀ uw ∈ S, qpObjective ε uwStar.1 uwStar.2 ≤ qpObjective ε uw.1 uw.2) := rfl

@[simp, grind =] theorem isQPMinimizer_iff {ε : ℝ} {S : Set (EuclideanSpace ℝ (Fin 4) × ℝ)}
    {uwStar : EuclideanSpace ℝ (Fin 4) × ℝ} :
    IsQPMinimizer ε S uwStar ↔
      uwStar ∈ S ∧ ∀ uw ∈ S, qpObjective ε uwStar.1 uwStar.2 ≤ qpObjective ε uw.1 uw.2 := Iff.rfl

/-- **Theorem 3.1 feasible-set equality**: for linear gains $\alpha_1(r) = a_1 r$ and
$\alpha_2(r) = a_2 r$, the CBF-QP feasible set (15b)–(15c) with instantaneous barrier derivatives
coincides with the affine-QP feasible set (16b)–(16c) built from `rateBarrierGrad`,
`rateBarrierDrift`, `gimbalVertBarrierGrad`, and `gimbalVertBarrierDrift`. -/
theorem th_qp_form_feasibleSet_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Set (EuclideanSpace ℝ (Fin 4)))
    (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ δ γ a₁ a₂ ϕmin ϕmax : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ)
    (i : ι) :
    cbfQPFeasibleSet U
      (fun u ↦ ⟪rateBarrierGrad R zc fov σ₁ σ₂ δ p q ψ i, u⟫ +
        ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
          -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ^ 2) * ψ j)
      (fun u ↦ ⟪gimbalVertBarrierGrad ϕmin ϕmax (p i), u⟫)
      (rateBarrier R zc fov σ₁ σ₂ δ γ p q ψ i)
      (gimbalVertBarrier ϕmin ϕmax (p i))
      (fun r ↦ a₁ * r) (fun r ↦ a₂ * r) =
    affineQPFeasibleSet U
      (rateBarrierGrad R zc fov σ₁ σ₂ δ p q ψ i)
      (rateBarrierDrift R zc fov σ₁ σ₂ δ γ a₁ p q ψ i)
      (gimbalVertBarrierGrad ϕmin ϕmax (p i))
      (gimbalVertBarrierDrift ϕmin ϕmax a₂ (p i)) := by
  ext ⟨u, w⟩
  simp only [mem_cbfQPFeasibleSet_iff, mem_affineQPFeasibleSet_iff,
    rateBarrier_deriv_add_linear_eq, gimbalVertBarrier_deriv_add_linear_eq]

/-- **Theorem 3.1**: for linear comparison functions $\alpha_1(r) = a_1 r$
and $\alpha_2(r) = a_2 r$, `(u*, w*)` is a minimizer of the CBF-based QP (15) if and only if
`(u*, w*)` is a minimizer of the affine-constrained QP (16). -/
theorem th_qp_form_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ε : ℝ) (U : Set (EuclideanSpace ℝ (Fin 4)))
    (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ δ γ a₁ a₂ ϕmin ϕmax : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ)
    (i : ι) (uwStar : EuclideanSpace ℝ (Fin 4) × ℝ) :
    IsQPMinimizer ε
      (cbfQPFeasibleSet U
        (fun u ↦ ⟪rateBarrierGrad R zc fov σ₁ σ₂ δ p q ψ i, u⟫ +
          ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
            -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ^ 2) * ψ j)
        (fun u ↦ ⟪gimbalVertBarrierGrad ϕmin ϕmax (p i), u⟫)
        (rateBarrier R zc fov σ₁ σ₂ δ γ p q ψ i)
        (gimbalVertBarrier ϕmin ϕmax (p i))
        (fun r ↦ a₁ * r) (fun r ↦ a₂ * r)) uwStar ↔
    IsQPMinimizer ε
      (affineQPFeasibleSet U
        (rateBarrierGrad R zc fov σ₁ σ₂ δ p q ψ i)
        (rateBarrierDrift R zc fov σ₁ σ₂ δ γ a₁ p q ψ i)
        (gimbalVertBarrierGrad ϕmin ϕmax (p i))
        (gimbalVertBarrierDrift ϕmin ϕmax a₂ (p i))) uwStar := by
  rw [th_qp_form_feasibleSet_eq]

/-- **Remark 2 slack-variable feasibility**: whenever there exists `u ∈ U` satisfying the vertical
gimbal barrier constraint `0 ≤ ⟪χ₁, u⟫ + χ₂`, choosing `w = ⟪ξ₁, u⟫ + ξ₂` produces a feasible pair
`(u, w) ∈ affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂`. -/
theorem affineQPFeasibleSet_nonempty_of_gimbal {U : Set (EuclideanSpace ℝ (Fin 4))}
    {ξ₁ : EuclideanSpace ℝ (Fin 4)} {ξ₂ : ℝ} {χ₁ : EuclideanSpace ℝ (Fin 4)} {χ₂ : ℝ}
    (hu : ∃ u ∈ U, 0 ≤ ⟪χ₁, u⟫ + χ₂) :
    (affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂).Nonempty := by
  obtain ⟨u, huU, hχ⟩ := hu
  exact ⟨(u, ⟪ξ₁, u⟫ + ξ₂), huU, le_rfl, hχ⟩

/-- When `0 ∈ U` and `0 ≤ χ₂`, `(0, ξ₂)` belongs to `affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂`. -/
theorem affineQPFeasibleSet_nonempty_of_zero_mem {U : Set (EuclideanSpace ℝ (Fin 4))}
    (ξ₁ : EuclideanSpace ℝ (Fin 4)) (ξ₂ : ℝ) (χ₁ : EuclideanSpace ℝ (Fin 4)) {χ₂ : ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ U) (hχ₂ : 0 ≤ χ₂) :
    (affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂).Nonempty :=
  affineQPFeasibleSet_nonempty_of_gimbal ⟨0, h0, by simpa using hχ₂⟩

/-- `affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂` is closed whenever `U` is closed. -/
theorem isClosed_affineQPFeasibleSet {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsClosed U)
    (ξ₁ : EuclideanSpace ℝ (Fin 4)) (ξ₂ : ℝ) (χ₁ : EuclideanSpace ℝ (Fin 4)) (χ₂ : ℝ) :
    IsClosed (affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂) := by
  have heq : affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂ =
      (Prod.fst ⁻¹' U) ∩
      {uw : EuclideanSpace ℝ (Fin 4) × ℝ | uw.2 ≤ ⟪ξ₁, uw.1⟫ + ξ₂} ∩
      {uw : EuclideanSpace ℝ (Fin 4) × ℝ | 0 ≤ ⟪χ₁, uw.1⟫ + χ₂} := by
    ext uw; simp [and_assoc]
  rw [heq]
  exact ((hU.preimage continuous_fst).inter
    (isClosed_le continuous_snd
      ((continuous_const.inner continuous_fst).add continuous_const))).inter
    (isClosed_le continuous_const ((continuous_const.inner continuous_fst).add continuous_const))

/-- `affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂` is convex whenever `U` is convex. -/
theorem convex_affineQPFeasibleSet {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : Convex ℝ U)
    (ξ₁ : EuclideanSpace ℝ (Fin 4)) (ξ₂ : ℝ) (χ₁ : EuclideanSpace ℝ (Fin 4)) (χ₂ : ℝ) :
    Convex ℝ (affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂) := by
  rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 a b ha hb hab
  simp only [mem_affineQPFeasibleSet_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 ⊢
  refine ⟨hU h1.1 h2.1 ha hb hab, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hlin : a * ξ₂ + b * ξ₂ = ξ₂ := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1.2.1 ha, mul_le_mul_of_nonneg_left h2.2.1 hb]
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hlin : a * χ₂ + b * χ₂ = χ₂ := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1.2.2 ha, mul_le_mul_of_nonneg_left h2.2.2 hb]

/-- **Existence and uniqueness of the QP-based controller optimizer**: whenever `0 < ε`, `U` is
closed and convex, and `affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂` is nonempty, there exists a unique
global minimizer `(u*, w*)` of $\epsilon \Vert u \Vert^2 + |w|^2$ over the feasible set. -/
theorem existsUnique_isQPMinimizer_affineQP {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {ξ₁ : EuclideanSpace ℝ (Fin 4)} {ξ₂ : ℝ} {χ₁ : EuclideanSpace ℝ (Fin 4)} {χ₂ : ℝ}
    (hne : (affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂).Nonempty) :
    ∃! uwStar, IsQPMinimizer ε (affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂) uwStar := by
  let S := affineQPFeasibleSet U ξ₁ ξ₂ χ₁ χ₂
  obtain ⟨z₀, hz₀⟩ := hne
  let c₀ := qpObjective ε z₀.1 z₀.2
  let K : Set (EuclideanSpace ℝ (Fin 4) × ℝ) := {z ∈ S | qpObjective ε z.1 z.2 ≤ c₀}
  have hobj_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 4) × ℝ ↦ qpObjective ε z.1 z.2) := by
    simp only [qpObjective_eq_mul_norm_sq]
    exact (continuous_const.mul (continuous_norm.comp continuous_fst |>.pow 2)).add
      (continuous_snd.pow 2)
  have hK_closed : IsClosed K :=
    (isClosed_affineQPFeasibleSet hU_closed ξ₁ ξ₂ χ₁ χ₂).inter
      (isClosed_le hobj_cont continuous_const)
  have hc₀_nonneg : 0 ≤ c₀ := qpObjective_nonneg hε.le z₀.1 z₀.2
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 4) × ℝ)]
    refine ⟨Real.sqrt (c₀ / ε) + Real.sqrt c₀, fun ⟨u, w⟩ hz ↦ ?_⟩
    have hle : ε * ‖u‖ ^ 2 + w ^ 2 ≤ c₀ := by
      simpa only [qpObjective_eq_mul_norm_sq] using hz.2
    have hu_sq : ‖u‖ ^ 2 ≤ c₀ / ε := (le_div_iff₀' hε).mpr (by nlinarith [sq_nonneg w])
    have hw_sq : ‖w‖ ^ 2 ≤ c₀ := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖u‖]
    have hu_le : ‖u‖ ≤ Real.sqrt (c₀ / ε) := Real.le_sqrt_of_sq_le hu_sq
    have hw_le : ‖w‖ ≤ Real.sqrt c₀ := Real.le_sqrt_of_sq_le hw_sq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (hu_le.trans (le_add_of_nonneg_right (Real.sqrt_nonneg c₀)))
      (hw_le.trans (le_add_of_nonneg_left (Real.sqrt_nonneg (c₀ / ε))))
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨z₀, hz₀, le_rfl⟩
  obtain ⟨zStar, hzStarK, hzStar_min⟩ := hK_comp.exists_isMinOn hK_ne hobj_cont.continuousOn
  have hmin : IsQPMinimizer ε S zStar := by
    refine ⟨hzStarK.1, fun z hzS ↦ ?_⟩
    by_cases hzK : qpObjective ε z.1 z.2 ≤ c₀
    · exact hzStar_min ⟨hzS, hzK⟩
    · exact hzStarK.2.trans (not_le.mp hzK).le
  refine ⟨zStar, hmin, fun z₁ hz₁ ↦ ?_⟩
  by_contra hne_z
  have hS_conv : Convex ℝ S := convex_affineQPFeasibleSet hU_conv ξ₁ ξ₂ χ₁ χ₂
  let zm : EuclideanSpace ℝ (Fin 4) × ℝ :=
    ((1 / 2 : ℝ) • zStar.1 + (1 / 2 : ℝ) • z₁.1, (1 / 2 : ℝ) * zStar.2 + (1 / 2 : ℝ) * z₁.2)
  have hzmS : zm ∈ S := by
    have hm := hS_conv hmin.1 hz₁.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmeq : (1 / 2 : ℝ) • zStar + (1 / 2 : ℝ) • z₁ = zm := by
      ext <;> simp [zm, smul_eq_mul]
    rwa [hmeq] at hm
  have hval_eq : qpObjective ε z₁.1 z₁.2 = qpObjective ε zStar.1 zStar.2 :=
    le_antisymm (hz₁.2 zStar hmin.1) (hmin.2 z₁ hz₁.1)
  have hdiff_ne : zStar.1 ≠ z₁.1 ∨ zStar.2 ≠ z₁.2 := by
    by_contra hboth; push Not at hboth; exact hne_z (Prod.ext hboth.1 hboth.2).symm
  have hpara_u : ‖zm.1‖ ^ 2 + ‖(1 / 2 : ℝ) • (zStar.1 - z₁.1)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖zStar.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z₁.1‖ ^ 2 := by
    have hp := parallelogram_law_with_norm ℝ ((1 / 2 : ℝ) • zStar.1) ((1 / 2 : ℝ) • z₁.1)
    have h1 : (1 / 2 : ℝ) • zStar.1 + (1 / 2 : ℝ) • z₁.1 = zm.1 := rfl
    have h2 : (1 / 2 : ℝ) • zStar.1 - (1 / 2 : ℝ) • z₁.1 = (1 / 2 : ℝ) • (zStar.1 - z₁.1) := by
      rw [smul_sub]
    rw [h1, h2] at hp
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hp ⊢
    linarith
  have hstrict_gap : 0 < ε * ‖(1 / 2 : ℝ) • (zStar.1 - z₁.1)‖ ^ 2 +
      ((1 / 2 : ℝ) * (zStar.2 - z₁.2)) ^ 2 := by
    have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    rcases hdiff_ne with hu_ne | hw_ne
    · have h1 : 0 < ε * ‖(1 / 2 : ℝ) • (zStar.1 - z₁.1)‖ ^ 2 :=
        mul_pos hε (sq_pos_of_ne_zero
          (norm_ne_zero_iff.mpr (smul_ne_zero hhalf_ne (sub_ne_zero.mpr hu_ne))))
      linarith [sq_nonneg ((1 / 2 : ℝ) * (zStar.2 - z₁.2))]
    · have h2 : 0 < ((1 / 2 : ℝ) * (zStar.2 - z₁.2)) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hhalf_ne (sub_ne_zero.mpr hw_ne))
      linarith [mul_nonneg hε.le (sq_nonneg ‖(1 / 2 : ℝ) • (zStar.1 - z₁.1)‖)]
  have hmid_lt : qpObjective ε zm.1 zm.2 < qpObjective ε zStar.1 zStar.2 := by
    simp only [qpObjective_eq_mul_norm_sq] at hval_eq ⊢
    have hidentity :
        (ε * ‖zm.1‖ ^ 2 + zm.2 ^ 2) +
          (ε * ‖(1 / 2 : ℝ) • (zStar.1 - z₁.1)‖ ^ 2 + ((1 / 2 : ℝ) * (zStar.2 - z₁.2)) ^ 2) =
        (1 / 2 : ℝ) * (ε * ‖zStar.1‖ ^ 2 + zStar.2 ^ 2) +
          (1 / 2 : ℝ) * (ε * ‖z₁.1‖ ^ 2 + z₁.2 ^ 2) := by
      have hw_id : zm.2 ^ 2 + ((1 / 2 : ℝ) * (zStar.2 - z₁.2)) ^ 2 =
          (1 / 2 : ℝ) * zStar.2 ^ 2 + (1 / 2 : ℝ) * z₁.2 ^ 2 := by
        dsimp only [zm]; ring
      linear_combination ε * hpara_u + hw_id
    linarith
  linarith [hmin.2 zm hzmS]

/-- **Closed-loop forward invariance of the vertical gimbal angle barrier**: if
`0 ≤ gimbalVertBarrier ϕmin ϕmax (p 0)` and the vertical barrier constraint
`0 ≤ ⟪gimbalVertBarrierGrad ϕmin ϕmax (p s), u s⟫ + gimbalVertBarrierDrift ϕmin ϕmax a₂ (p s)`
holds along `IsSingleIntegratorTraj p u (Ici 0)`, then `0 ≤ gimbalVertBarrier ϕmin ϕmax (p t)`
holds for all `t ≥ 0`. -/
theorem gimbalVertBarrier_nonneg_of_cbf {ϕmin ϕmax a₂ : ℝ}
    {p u : ℝ → EuclideanSpace ℝ (Fin 4)} (hp : IsSingleIntegratorTraj p u (Ici 0))
    (h0 : 0 ≤ gimbalVertBarrier ϕmin ϕmax (p 0))
    (hcbf : ∀ s ∈ Ici (0 : ℝ),
      0 ≤ ⟪gimbalVertBarrierGrad ϕmin ϕmax (p s), u s⟫ +
        gimbalVertBarrierDrift ϕmin ϕmax a₂ (p s))
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gimbalVertBarrier ϕmin ϕmax (p t) := by
  have hd0 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ -gimbalVertBarrier ϕmin ϕmax (p r))
      (-⟪gimbalVertBarrierGrad ϕmin ϕmax (p s), u s⟫) (Ici 0) s := fun s hs ↦
    (hasDerivAt_gimbalVertBarrier ϕmin ϕmax (hp s hs)).neg.hasDerivWithinAt
  have hcont : ContinuousOn (fun r ↦ -gimbalVertBarrier ϕmin ϕmax (p r)) (Ici 0) :=
    fun s hs ↦ (hd0 s hs).continuousWithinAt
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun r ↦ -gimbalVertBarrier ϕmin ϕmax (p r))
      (-⟪gimbalVertBarrierGrad ϕmin ϕmax (p s), u s⟫) (Ici s) s := fun s hs ↦
    (hd0 s hs).mono (Ici_subset_Ici.mpr hs)
  have hdecay := ODE.barrier_le_mul_exp_of_hasDerivWithinAt
    (g := fun x ↦ -gimbalVertBarrier ϕmin ϕmax x)
    (α := a₂) hcont hd (fun s hs ↦ by
      have h1 := hcbf s hs
      rw [gimbalVertBarrierDrift_def] at h1
      linarith) ht
  have h1 : -gimbalVertBarrier ϕmin ϕmax (p t) ≤
      -gimbalVertBarrier ϕmin ϕmax (p 0) * Real.exp (-a₂ * t) := hdecay.1
  nlinarith [Real.exp_pos (-a₂ * t)]

/-- **Closed-loop task-completion rate preservation**: on a nonempty drone team `ι`, if
`NoVoronoiBoundary`, non-collision, continuity of `p`, and `IsRegularObservation` on
`voronoiCell ... i` hold on `[0, ∞)`, initially $\sum_i I_i(0) \ge \gamma$ (i.e.
`0 ≤ ∑ i, rateBarrier ... 0 i`), and the CBF constraints
`w s i ≤ ⟪rateBarrierGrad ..., u s i⟫ + rateBarrierDrift ...` hold with nonnegative total slack
`0 ≤ ∑ i, w s i` for all `s ≥ 0`, then $\gamma \le \sum_i I_i(t)$ holds for all `t ≥ 0`. -/
theorem gamma_le_sum_droneContribution_of_cbf {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ γ a₁ : ℝ}
    {p u : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : ℝ → κ → ℝ} {w : ℝ → ι → ℝ}
    (hp_cont : Continuous p)
    (hpu : ∀ i, IsSingleIntegratorTraj (fun s ↦ p s i) (fun s ↦ u s i) (Ici 0))
    (hψ : IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ (Ici 0))
    (hnb : ∀ s ∈ Ici (0 : ℝ), NoVoronoiBoundary R zc fov σ₁ σ₂ (p s) q)
    (hw : ∀ s ∈ Ici (0 : ℝ), ∀ k j, worldRelVec zc (p s k) (q j) ≠ 0)
    (hreg : ∀ s ∈ Ici (0 : ℝ), ∀ i, ∀ j ∈ voronoiCell R zc fov σ₁ σ₂ (p s) q i,
      IsRegularObservation (R i) zc (p s i) (q j))
    (h0 : γ ≤ ∑ i, droneContribution R zc fov σ₁ σ₂ δ (p 0) q (ψ 0) i)
    (hcbf : ∀ s ∈ Ici (0 : ℝ), ∀ i,
      w s i ≤ ⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p s) q (ψ s) i, u s i⟫ +
        rateBarrierDrift R zc fov σ₁ σ₂ δ γ a₁ (p s) q (ψ s) i)
    (hw_sum : ∀ s ∈ Ici (0 : ℝ), 0 ≤ ∑ i, w s i)
    {t : ℝ} (ht : 0 ≤ t) :
    γ ≤ ∑ i, droneContribution R zc fov σ₁ σ₂ δ (p t) q (ψ t) i := by
  let B : ℝ → ℝ := fun r ↦ -(∑ i, rateBarrier R zc fov σ₁ σ₂ δ γ (p r) q (ψ r) i)
  have hB_deriv0 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt B
      (-∑ i, (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p s) q (ψ s) i, u s i⟫ +
        ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p s) q i,
          -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p s i) (q j) ^ 2) * ψ s j)) (Ici 0) s := by
    intro s hs
    have hi : ∀ i ∈ Finset.univ,
        HasDerivWithinAt (fun r ↦ rateBarrier R zc fov σ₁ σ₂ δ γ (p r) q (ψ r) i)
          (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p s) q (ψ s) i, u s i⟫ +
            ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p s) q i,
              -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p s i) (q j) ^ 2) * ψ s j) (Ici 0) s :=
      fun i _ ↦ (hasDerivAt_rateBarrier hp_cont.continuousAt (hpu i s hs) hψ hs (hnb s hs)
        (hw s hs) (hreg s hs i)).hasDerivWithinAt
    exact (HasDerivWithinAt.fun_sum hi).neg
  have hB_cont : ContinuousOn B (Ici 0) := fun s hs ↦ (hB_deriv0 s hs).continuousWithinAt
  have hB_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt B
      (-∑ i, (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p s) q (ψ s) i, u s i⟫ +
        ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p s) q i,
          -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p s i) (q j) ^ 2) * ψ s j)) (Ici s) s :=
    fun s hs ↦ (hB_deriv0 s hs).mono (Ici_subset_Ici.mpr hs)
  have hB_le : ∀ s, 0 ≤ s →
      (-∑ i, (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p s) q (ψ s) i, u s i⟫ +
        ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p s) q i,
          -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p s i) (q j) ^ 2) * ψ s j)) ≤
      -a₁ * B s := fun s hs ↦ by
    have hsum_w : ∑ i, w s i ≤
        ∑ i, (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p s) q (ψ s) i, u s i⟫ +
          rateBarrierDrift R zc fov σ₁ σ₂ δ γ a₁ (p s) q (ψ s) i) :=
      Finset.sum_le_sum fun i _ ↦ hcbf s hs i
    have hrew :
        (∑ i, (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p s) q (ψ s) i, u s i⟫ +
          ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ (p s) q i,
            -(δ ^ 2 * coveragePerf (R i) zc fov σ₁ σ₂ (p s i) (q j) ^ 2) * ψ s j)) +
        a₁ * (∑ i, rateBarrier R zc fov σ₁ σ₂ δ γ (p s) q (ψ s) i) =
        ∑ i, (⟪rateBarrierGrad R zc fov σ₁ σ₂ δ (p s) q (ψ s) i, u s i⟫ +
          rateBarrierDrift R zc fov σ₁ σ₂ δ γ a₁ (p s) q (ψ s) i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact rateBarrier_deriv_add_linear_eq R zc fov σ₁ σ₂ δ γ a₁ (p s) q (ψ s) i (u s i)
    have hw0 := hw_sum s hs
    have haB : -a₁ * B s = a₁ * ∑ i, rateBarrier R zc fov σ₁ σ₂ δ γ (p s) q (ψ s) i := by
      dsimp only [B]; ring
    rw [haB]
    linarith
  have hdecay := ODE.barrier_le_mul_exp_of_hasDerivWithinAt (g := fun r : ℝ ↦ r) (x := B)
    (α := a₁) hB_cont hB_deriv hB_le ht
  have hB0 : B 0 ≤ 0 := by
    dsimp only [B]
    rw [sum_rateBarrier_eq]
    linarith
  have hBt : B t ≤ 0 := hdecay.1.trans (mul_nonpos_of_nonpos_of_nonneg hB0 (Real.exp_pos _).le)
  dsimp only [B] at hBt
  rw [sum_rateBarrier_eq] at hBt
  linarith

end QPController

/-! ## 4. Benchmark Witnesses for Printed Theorem 3.1 / Appendix A Errata -/

section ErrataWitnesses

/-- **Counterexample to printed $\xi_{1i}$ in Theorem 3.1 equation (17a)**: on the Section 5
benchmark workspace (`zc = 1`, `fov = π/6`, `σ₁ = 13/100`, `σ₂ = 18/100`, `δ = 5`) with
`ψ = ![1]`, there exist `R`, `p`, `q` in the benchmark domain where `NoVoronoiBoundary` and
`IsRegularObservation` hold, `rateBarrierGrad` is nonzero, and the printed vector
`printedRateBarrierGrad` (which multiplies each summand by an extra factor of $h(p_i, q_j) < 1$)
is strictly unequal to `rateBarrierGrad`. -/
theorem exists_printed_xi1_ne_rateBarrierGrad :
    ∃ (R : Fin 1 → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (p : Fin 1 → EuclideanSpace ℝ (Fin 4)) (q : Fin 1 → EuclideanSpace ℝ (Fin 5)),
      let ψ : Fin 1 → ℝ := fun _ ↦ 1
      IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} (p 0) ∧
      0 < gimbalVert (p 0) ∧
      IsInVirtualSpace {w | w 0 ∈ Icc (-1) 1 ∧ w 1 ∈ Icc (-1) 1 ∧ w 2 ∈ Icc 0 (1 / 2)} (q 0) ∧
      Real.pi / 6 ≤ viewVert (q 0) ∧
      NoVoronoiBoundary R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q ∧
      IsRegularObservation (R 0) 1 (p 0) (q 0) ∧
      rateBarrierGrad R 1 (Real.pi / 6) (13 / 100) (18 / 100) 5 p q ψ 0 ≠ 0 ∧
      printedRateBarrierGrad R 1 (Real.pi / 6) (13 / 100) (18 / 100) 5 p q ψ 0 ≠
        rateBarrierGrad R 1 (Real.pi / 6) (13 / 100) (18 / 100) 5 p q ψ 0 := by
  obtain ⟨R₀, p₀, q₀, hp_in, hp_pos, hq_in, hq_vert, hreg, hgrad_ne, _, hh_lt⟩ :=
    exists_isRegularObservation_gradient_coveragePerf_ne_zero
  let R : Fin 1 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun _ ↦ R₀
  let p : Fin 1 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ p₀
  let q : Fin 1 → EuclideanSpace ℝ (Fin 5) := fun _ ↦ q₀
  let ψ : Fin 1 → ℝ := fun _ ↦ 1
  have hcell : voronoiCell R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q 0 = Finset.univ := by
    ext j; fin_cases j; simp [mem_voronoiCell_iff]
  have htrue : rateBarrierGrad R 1 (Real.pi / 6) (13 / 100) (18 / 100) 5 p q ψ 0 =
      (5 : ℝ) •
        gradient (fun p' ↦ coveragePerf R₀ 1 (Real.pi / 6) (13 / 100) (18 / 100) p' q₀) p₀ := by
    simp [rateBarrierGrad_def, hcell, R, p, q, ψ]
  have hprint : printedRateBarrierGrad R 1 (Real.pi / 6) (13 / 100) (18 / 100) 5 p q ψ 0 =
      (5 * coveragePerf R₀ 1 (Real.pi / 6) (13 / 100) (18 / 100) p₀ q₀) •
        gradient (fun p' ↦ coveragePerf R₀ 1 (Real.pi / 6) (13 / 100) (18 / 100) p' q₀) p₀ := by
    simp [printedRateBarrierGrad_def, hcell, R, p, q, ψ]
  have htrue_ne : rateBarrierGrad R 1 (Real.pi / 6) (13 / 100) (18 / 100) 5 p q ψ 0 ≠ 0 := by
    rw [htrue]; exact smul_ne_zero (by norm_num) hgrad_ne
  refine ⟨R, p, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p] using hp_in
  · simpa [p] using hp_pos
  · simpa [q] using hq_in
  · simpa [q] using hq_vert
  · intro j; fin_cases j
    exact ⟨0, fun k ↦ by fin_cases k; exact le_rfl, fun k _ ↦ by fin_cases k; rfl⟩
  · simpa [R, p, q] using hreg
  · simpa [R, p, q, ψ] using htrue_ne
  · intro heq
    have heq' :
        (5 * coveragePerf R₀ 1 (Real.pi / 6) (13 / 100) (18 / 100) p₀ q₀) •
          gradient (fun p' ↦ coveragePerf R₀ 1 (Real.pi / 6) (13 / 100) (18 / 100) p' q₀) p₀ =
        (5 : ℝ) •
          gradient (fun p' ↦ coveragePerf R₀ 1 (Real.pi / 6) (13 / 100) (18 / 100) p' q₀) p₀ := by
      simpa [R, p, q, ψ, hprint, htrue] using heq
    have hscal := smul_left_injective ℝ hgrad_ne heq'
    linarith [hh_lt]

/-- **Counterexample to printed $\chi_{1i}$ in equation (18a) and Appendix A equation (21)**:
for $\phi_{\min} = 0$, $\phi_{\max} = \pi/2$, and the initial downward gimbal state
$p = [0, 0, 0, \pi/2]^\top$, `printedGimbalVertBarrierGrad` differs strictly from the true
gradient `gimbalVertBarrierGrad`, and for outward gimbal velocity $u = [0, 0, 0, 2]^\top$ with
$a_2 = 1$, the printed constraint evaluates to $+\pi + \frac{3\pi^2}{16} > 0$ whereas the true
CBF rate $\dot{b}_{i,\phi} + a_2 b_{i,\phi}$ equals $-\pi + \frac{3\pi^2}{16} < 0$. -/
theorem exists_printed_chi1_ne_gimbalVertBarrierGrad :
    let p := mkDroneState 0 0 0 (Real.pi / 2)
    let u := mkDroneState 0 0 0 2
    IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} p ∧
    0 ≤ gimbalVertBarrier 0 (Real.pi / 2) p ∧
    printedGimbalVertBarrierGrad 0 (Real.pi / 2) p ≠ gimbalVertBarrierGrad 0 (Real.pi / 2) p ∧
    0 < ⟪printedGimbalVertBarrierGrad 0 (Real.pi / 2) p, u⟫ +
      gimbalVertBarrierDrift 0 (Real.pi / 2) 1 p ∧
    ⟪gimbalVertBarrierGrad 0 (Real.pi / 2) p, u⟫ +
      gimbalVertBarrierDrift 0 (Real.pi / 2) 1 p < 0 := by
  intro p u
  have hpi := Real.pi_pos
  have hpi_le_four : Real.pi ≤ 4 := Real.pi_le_four
  have hp_in : IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} p := by
    simp only [p, isInDroneSpace_iff, dronePos2D_mkDroneState, gimbalHoriz_mkDroneState,
      gimbalVert_mkDroneState]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by positivity⟩, ⟨by positivity, le_rfl⟩⟩
  have hb_nonneg : 0 ≤ gimbalVertBarrier 0 (Real.pi / 2) p := by
    dsimp only [p]
    exact gimbalVertBarrier_nonneg_of_mem_Icc ⟨div_nonneg Real.pi_pos.le (by norm_num), le_rfl⟩
  have hprint_val : ⟪printedGimbalVertBarrierGrad 0 (Real.pi / 2) p, u⟫ +
      gimbalVertBarrierDrift 0 (Real.pi / 2) 1 p =
      2 * (Real.pi / 2) + 3 * (Real.pi / 4) ^ 2 := by
    simp only [printedGimbalVertBarrierGrad_def, gimbalVertBarrierDrift_def,
      gimbalVertBarrier_def, inner_mkDroneState, p, u, droneX_mkDroneState, droneY_mkDroneState,
      gimbalHoriz_mkDroneState, gimbalVert_mkDroneState]
    ring
  have htrue_val : ⟪gimbalVertBarrierGrad 0 (Real.pi / 2) p, u⟫ +
      gimbalVertBarrierDrift 0 (Real.pi / 2) 1 p =
      -2 * (Real.pi / 2) + 3 * (Real.pi / 4) ^ 2 := by
    simp only [gimbalVertBarrierGrad_def, gimbalVertBarrierDrift_def,
      gimbalVertBarrier_def, inner_mkDroneState, p, u, droneX_mkDroneState, droneY_mkDroneState,
      gimbalHoriz_mkDroneState, gimbalVert_mkDroneState]
    ring
  refine ⟨hp_in, hb_nonneg, ?_, ?_, ?_⟩
  · intro heq
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ gimbalVert v) heq
    simp only [printedGimbalVertBarrierGrad_def, gimbalVertBarrierGrad_def,
      gimbalVert_mkDroneState, p] at h3
    linarith
  · rw [hprint_val]; positivity
  · rw [htrue_val]; nlinarith

end ErrataWitnesses

end Papers.arxiv_2404_13915
