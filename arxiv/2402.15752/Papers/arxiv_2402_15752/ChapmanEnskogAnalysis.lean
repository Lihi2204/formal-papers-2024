module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baihui Chen, Chengjie Zhan, Zhenhua Chai,
   Baochang Shi, "A phase-field-based lattice Boltzmann method for two-phase flows with the
   interfacial mass/heat transfer", arXiv:2402.15752 (v1), https://arxiv.org/abs/2402.15752v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.DiscreteVelocityLattice
public import Papers.arxiv_2402_15752.GoverningEquations
public import Papers.arxiv_2402_15752.TwoScalarLBM
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapman–Enskog Multiscale Analysis of the Two-Scalar Lattice Boltzmann Model

Formalizes Appendix A (`\label{CE_analysis}`, lines 755–829) and the local gradient recovery
derivation (`\ref{39}`, lines 336–344) of `arXiv:2402.15752v1` on a general discrete velocity
lattice `DiscreteVelocityLattice d ι` using Euclidean calculus operators on slow time scales
$(t_1, t_2)$ and slow spatial scale $\mathbf{x}_1$.

## Main declarations

- `Papers.arxiv_2402_15752.dt1Scalar`, `dt2Scalar`, `dt1Vec`, `grad1Scalar`, `div1Vec`,
  `ceConvectiveOp`: multiscale differential operators on slow variables $(t_1, t_2, \mathbf{x}_1)$
  and $D_{1i} = \partial_{t_1} + \mathbf{c}_i \cdot \nabla_1$ (`\ref{expansion}`, line 797).
- `Papers.arxiv_2402_15752.multiscale_chain_rule_deriv_t`, `multiscale_chain_rule_grad_x`,
  `multiscale_chain_rule_convective`: exact chain rules
  $\partial_t = \epsilon \partial_{t_1} + \epsilon^2 \partial_{t_2}$ and
  $\nabla = \epsilon \nabla_1$ (`\ref{expansion}`).
- `Papers.arxiv_2402_15752.ce_taylor_perturbation_identity`, `ce_hierarchy_of_near_zero`,
  `ce_taylor_hierarchy_from_bgk_residual`: polynomial Taylor expansion (Eq. 783) and extraction
  of the $O(1)$ (`\ref{5a}`), $O(\epsilon)$ (`\ref{5b}`), and $O(\epsilon^2)$ (`\ref{5c}`)
  hierarchy equations.
- `Papers.arxiv_2402_15752.ce_macro_moment_consistency`, `sum_ceConvectiveOp_eq`,
  `sum_ceConvectiveOp_twoScalarEq1`, `sum_vel_smul_ceConvectiveOp_twoScalarEq1`: moment
  compatibility (`\ref{sum}`) and Euclidean divergence/gradient commutation identities.
- `Papers.arxiv_2402_15752.ce_order_one_continuity`: $O(\epsilon)$ continuity equation
  $\partial_{t_1} c_1 + \nabla_1 \cdot (c_1 \mathbf{u}) = M_{H_1}^{(1)}$ (`\ref{1epsilon}`).
- `Papers.arxiv_2402_15752.ce_local_grad_c1_exact`, `ce_local_grad_c2_exact`: derivation of
  the local gradient schemes (`\ref{39}`) from the first velocity moment of (`\ref{23}`).
- `Papers.arxiv_2402_15752.ce_second_convective_elimination`, `ce_order_two_pointwise`,
  `ce_order_two_macro`: elimination (`\ref{19}`), pointwise $O(\epsilon^2)$ equation (`\ref{24}`),
  and macroscopic $O(\epsilon^2)$ equation (`\ref{2epsilon}`) with
  $D_1 = \delta t(\tau_{h_1} - 1/2) c_s^2$.
- `Papers.arxiv_2402_15752.ce_recover_two_scalar_species1`: full recovery of the two-scalar
  governing equation (`\ref{two-scalar_1}` / `\ref{1.1}`, Eq. 827) at $O(\epsilon) + O(\epsilon^2)$.

## Source correspondence

- `document.tex`: Appendix A (`\label{CE_analysis}`,
  lines 755–829) and Section 3.3 (`\ref{39}`, lines 336–344) of `arXiv:2402.15752v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_15752

open Filter InnerProductSpace Metric NumericalAnalysis.FiniteVolume Topology
open scoped Gradient

/-! ### Section A.1: Multiscale differential operators and chain rules (`\ref{expansion}`) -/

section MultiscaleOperators

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-- First-order slow-time partial derivative $\partial_{t_1} f(t_1, t_2, \mathbf{x}_1)$
(`\ref{expansion}`). -/
noncomputable def dt1Scalar (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ f s t₂ x₁) t₁

/-- Unfolding lemma for `dt1Scalar`. -/
theorem dt1Scalar_def (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    dt1Scalar f t₁ t₂ x₁ = deriv (fun s ↦ f s t₂ x₁) t₁ :=
  rfl

/-- Second-order slow-time partial derivative $\partial_{t_2} f(t_1, t_2, \mathbf{x}_1)$
(`\ref{expansion}`). -/
noncomputable def dt2Scalar (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ f t₁ s x₁) t₂

/-- Unfolding lemma for `dt2Scalar`. -/
theorem dt2Scalar_def (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    dt2Scalar f t₁ t₂ x₁ = deriv (fun s ↦ f t₁ s x₁) t₂ :=
  rfl

/-- First-order slow-time vector partial derivative
$\partial_{t_1} \mathbf{F}(t_1, t_2, \mathbf{x}_1)$ (`\ref{expansion}`). -/
noncomputable def dt1Vec (F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (fun s ↦ F s t₂ x₁) t₁ 1

/-- Unfolding lemma for `dt1Vec`. -/
theorem dt1Vec_def (F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    dt1Vec F t₁ t₂ x₁ = fderiv ℝ (fun s ↦ F s t₂ x₁) t₁ 1 :=
  rfl

/-- Slow-space gradient $\nabla_1 f(t_1, t_2, \mathbf{x}_1)$ (`\ref{expansion}`). -/
noncomputable def grad1Scalar (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∇ (f t₁ t₂) x₁

/-- Unfolding lemma for `grad1Scalar`. -/
theorem grad1Scalar_def (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    grad1Scalar f t₁ t₂ x₁ = ∇ (f t₁ t₂) x₁ :=
  rfl

/-- Slow-space divergence $\nabla_1 \cdot \mathbf{F}(t_1, t_2, \mathbf{x}_1)$
(`\ref{expansion}`). -/
noncomputable def div1Vec (F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.PDE.pointwiseDiv (F t₁ t₂) x₁

/-- Unfolding lemma for `div1Vec`. -/
theorem div1Vec_def (F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    div1Vec F t₁ t₂ x₁ = TauCeti.PDE.pointwiseDiv (F t₁ t₂) x₁ :=
  rfl

/-- First-order convective derivative $D_{1i} f = (\partial_{t_1} + \mathbf{c}_i \cdot \nabla_1) f$
along lattice velocity $\mathbf{c}_i$ (line 797). -/
noncomputable def ceConvectiveOp (i : ι) (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dt1Scalar f t₁ t₂ x₁ + inner ℝ (L.vel i) (grad1Scalar f t₁ t₂ x₁)

/-- Unfolding lemma for `ceConvectiveOp`. -/
theorem ceConvectiveOp_def (i : ι) (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    ceConvectiveOp L i f t₁ t₂ x₁ =
      dt1Scalar f t₁ t₂ x₁ + inner ℝ (L.vel i) (grad1Scalar f t₁ t₂ x₁) :=
  rfl

/-- Multiscale temporal chain rule (`\ref{expansion}`): for $t_1 = \epsilon t$,
$t_2 = \epsilon^2 t$, and $\mathbf{x}_1 = \epsilon \mathbf{x}$,
$\partial_t [f(\epsilon t, \epsilon^2 t, \epsilon \mathbf{x})]
= \epsilon \partial_{t_1} f + \epsilon^2 \partial_{t_2} f$. -/
theorem multiscale_chain_rule_deriv_t
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 (ε • x)) (ε * t, ε ^ 2 * t)) :
    deriv (fun s ↦ f (ε * s) (ε ^ 2 * s) (ε • x)) t =
      ε * dt1Scalar f (ε * t) (ε ^ 2 * t) (ε • x) +
        ε ^ 2 * dt2Scalar f (ε * t) (ε ^ 2 * t) (ε • x) := by
  have hp1 : HasDerivAt (fun r : ℝ ↦ (r, ε ^ 2 * t)) ((1 : ℝ), (0 : ℝ)) (ε * t) :=
    (hasDerivAt_id (ε * t)).prodMk (hasDerivAt_const (ε * t) (ε ^ 2 * t))
  have h1 := (hf.hasFDerivAt.comp (ε * t) hp1.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun r ↦ f r (ε ^ 2 * t) (ε • x)) _ (ε * t) at h1
  have hp2 : HasDerivAt (fun r : ℝ ↦ (ε * t, r)) ((0 : ℝ), (1 : ℝ)) (ε ^ 2 * t) :=
    (hasDerivAt_const (ε ^ 2 * t) (ε * t)).prodMk (hasDerivAt_id (ε ^ 2 * t))
  have h2 := (hf.hasFDerivAt.comp (ε ^ 2 * t) hp2.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun r ↦ f (ε * t) r (ε • x)) _ (ε ^ 2 * t) at h2
  have hpa : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  have hpb : HasDerivAt (fun s : ℝ ↦ ε ^ 2 * s) (ε ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (ε ^ 2)
  have hpab : HasDerivAt (fun s : ℝ ↦ (ε * s, ε ^ 2 * s)) (ε, ε ^ 2) t :=
    hpa.prodMk hpb
  have hcomp := (hf.hasFDerivAt.comp t hpab.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun s ↦ f (ε * s) (ε ^ 2 * s) (ε • x)) _ t at hcomp
  have hsplit : (ε, ε ^ 2) = ε • ((1 : ℝ), (0 : ℝ)) + (ε ^ 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hcomp.deriv, dt1Scalar_def, dt2Scalar_def, h1.deriv, h2.deriv]
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Multiscale spatial chain rule (`\ref{expansion}`): for $t_1 = \epsilon t$,
$t_2 = \epsilon^2 t$, and $\mathbf{x}_1 = \epsilon \mathbf{x}$,
$\nabla [f(\epsilon t, \epsilon^2 t, \epsilon \mathbf{x})] = \epsilon \nabla_1 f$. -/
theorem multiscale_chain_rule_grad_x
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ (f (ε * t) (ε ^ 2 * t)) (ε • x)) :
    ∇ (fun y ↦ f (ε * t) (ε ^ 2 * t) (ε • y)) x =
      ε • grad1Scalar f (ε * t) (ε ^ 2 * t) (ε • x) := by
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ε • y)
      (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).const_smul ε
  have hcomp : HasFDerivAt (fun y ↦ f (ε * t) (ε ^ 2 * t) (ε • y))
      ((fderiv ℝ (f (ε * t) (ε ^ 2 * t)) (ε • x)).comp
        (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hf.hasFDerivAt.comp x hs
  rw [grad1Scalar_def, gradient, gradient, hcomp.fderiv]
  ext α
  simp [map_smul, smul_eq_mul]

/-- Multiscale spatial divergence chain rule (`\ref{expansion}`): for $t_1 = \epsilon t$,
$t_2 = \epsilon^2 t$, and $\mathbf{x}_1 = \epsilon \mathbf{x}$,
$\nabla \cdot [\mathbf{F}(\epsilon t, \epsilon^2 t, \epsilon \mathbf{x})]
= \epsilon \nabla_1 \cdot \mathbf{F}$. -/
theorem multiscale_chain_rule_div_x
    {F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ (F (ε * t) (ε ^ 2 * t)) (ε • x)) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ F (ε * t) (ε ^ 2 * t) (ε • y)) x =
      ε * div1Vec F (ε * t) (ε ^ 2 * t) (ε • x) := by
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ε • y)
      (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).const_smul ε
  have hcomp : HasFDerivAt (fun y ↦ F (ε * t) (ε ^ 2 * t) (ε • y))
      ((fderiv ℝ (F (ε * t) (ε ^ 2 * t)) (ε • x)).comp
        (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hF.hasFDerivAt.comp x hs
  simp only [div1Vec_def, TauCeti.PDE.pointwiseDiv_apply, hcomp.fderiv]
  have hlin : (((fderiv ℝ (F (ε * t) (ε ^ 2 * t)) (ε • x)).comp
      (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ε • (fderiv ℝ (F (ε * t) (ε ^ 2 * t)) (ε • x) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    ext v
    simp
  rw [hlin, map_smul, smul_eq_mul]

/-- Multiscale convective chain rule (`\ref{expansion}`, line 785):
$(\partial_t + \mathbf{c}_i \cdot \nabla)[f(\epsilon t, \epsilon^2 t, \epsilon \mathbf{x})]
= \epsilon D_{1i} f + \epsilon^2 \partial_{t_2} f$. -/
theorem multiscale_chain_rule_convective
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hft : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 (ε • x)) (ε * t, ε ^ 2 * t))
    (hfx : DifferentiableAt ℝ (f (ε * t) (ε ^ 2 * t)) (ε • x)) (i : ι) :
    deriv (fun s ↦ f (ε * s) (ε ^ 2 * s) (ε • x)) t +
        inner ℝ (L.vel i) (∇ (fun y ↦ f (ε * t) (ε ^ 2 * t) (ε • y)) x) =
      ε * ceConvectiveOp L i f (ε * t) (ε ^ 2 * t) (ε • x) +
        ε ^ 2 * dt2Scalar f (ε * t) (ε ^ 2 * t) (ε • x) := by
  rw [multiscale_chain_rule_deriv_t hft, multiscale_chain_rule_grad_x hfx, ceConvectiveOp_def,
    inner_smul_right]
  ring

end MultiscaleOperators

/-! ### Section A.2: Taylor perturbation identity & $\epsilon$-hierarchy (Eqs. 783–795) -/

section TaylorHierarchy

/-- Exact polynomial identity in $\epsilon$ matching the Taylor-expanded discrete BGK equation
(Eq. 783) with $D_i = \epsilon D_{1i} + \epsilon^2 \partial_{t_2}$,
$h_{1,i} = h_{1,i}^{(0)} + \epsilon h_{1,i}^{(1)} + \epsilon^2 h_{1,i}^{(2)}$,
$H_{1,i} = \epsilon H_{1,i}^{(1)} + \epsilon^2 H_{1,i}^{(2)}$, and
$\widetilde{H}_{1,i} = \epsilon^2 \widetilde{H}_{1,i}^{(2)}$ to the hierarchy equations
(`\ref{5a}`, `\ref{5b}`, `\ref{5c}`). -/
theorem ce_taylor_perturbation_identity
    (τ δt ε hEq h0 h1 h2 H1 H2 Htilde2 dt1H0 dt2H0 D1H1 D1sqH0 : ℝ) :
    (ε * dt1H0 + ε ^ 2 * (dt2H0 + D1H1 + (δt / 2) * D1sqH0) +
      ε ^ 3 * (dt2H0 + (δt / 2) * (dt1H0 + dt2H0)) +
      ε ^ 4 * ((δt / 2) * dt2H0)) -
      (-(1 / (τ * δt)) * ((h0 + ε * h1 + ε ^ 2 * h2) - hEq) +
        (1 - 1 / (2 * τ)) * (ε * H1 + ε ^ 2 * H2) + ε ^ 2 * Htilde2) =
    (1 / (τ * δt)) * (h0 - hEq) +
      ε * (dt1H0 + (1 / (τ * δt)) * h1 - (1 - 1 / (2 * τ)) * H1) +
      ε ^ 2 * (dt2H0 + D1H1 + (δt / 2) * D1sqH0 +
        (1 / (τ * δt)) * h2 - (1 - 1 / (2 * τ)) * H2 - Htilde2) +
      ε ^ 3 * (dt2H0 + (δt / 2) * (dt1H0 + dt2H0)) +
      ε ^ 4 * ((δt / 2) * dt2H0) := by
  ring

private lemma poly_const_zero_of_ball {a₀ a₁ a₂ a₃ a₄ r : ℝ} (hr : 0 < r)
    (h : ∀ ε ∈ ball (0 : ℝ) r \ {0},
      a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄ = 0) :
    a₀ = 0 := by
  have hcont : Continuous (fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄) := by
    fun_prop
  have ht1 : Tendsto (fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄)
      (𝓝[≠] 0) (𝓝 a₀) := by
    have h0 : a₀ + (0 : ℝ) * a₁ + (0 : ℝ) ^ 2 * a₂ + (0 : ℝ) ^ 3 * a₃ + (0 : ℝ) ^ 4 * a₄ = a₀ := by
      ring
    simpa [h0] using (hcont.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
  have ht2 : Tendsto (fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄)
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [inter_mem_nhdsWithin {0}ᶜ (ball_mem_nhds (0 : ℝ) hr)] with ε hε
    exact (h ε ⟨hε.2, hε.1⟩).symm
  exact tendsto_nhds_unique ht1 ht2

/-- Polynomial coefficient extraction near $\epsilon = 0$: if
$a_0 + \epsilon a_1 + \epsilon^2 a_2 + \epsilon^3 a_3 + \epsilon^4 a_4 = 0$ on a punctured
neighborhood of $0$, then $a_0 = 0$, $a_1 = 0$, and $a_2 = 0$. -/
theorem ce_hierarchy_of_near_zero {a₀ a₁ a₂ a₃ a₄ r : ℝ} (hr : 0 < r)
    (h : ∀ ε ∈ ball (0 : ℝ) r \ {0},
      a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄ = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have ha₀ : a₀ = 0 := poly_const_zero_of_ball hr h
  have h1 : ∀ ε ∈ ball (0 : ℝ) r \ {0},
      a₁ + ε * a₂ + ε ^ 2 * a₃ + ε ^ 3 * a₄ + ε ^ 4 * 0 = 0 := by
    intro ε hε
    have hε0 : ε ≠ 0 := hε.2
    have hmul : ε * (a₁ + ε * a₂ + ε ^ 2 * a₃ + ε ^ 3 * a₄) = 0 := by
      have h' := h ε hε
      rw [ha₀] at h'
      linarith [show a₁ * ε + ε ^ 2 * a₂ + ε ^ 3 * a₃ + ε ^ 4 * a₄ =
        ε * (a₁ + ε * a₂ + ε ^ 2 * a₃ + ε ^ 3 * a₄) by ring]
    have hlin := (mul_eq_zero.mp hmul).resolve_left hε0
    linarith
  have ha₁ : a₁ = 0 := poly_const_zero_of_ball hr h1
  have h2 : ∀ ε ∈ ball (0 : ℝ) r \ {0},
      a₂ + ε * a₃ + ε ^ 2 * a₄ + ε ^ 3 * 0 + ε ^ 4 * 0 = 0 := by
    intro ε hε
    have hε0 : ε ≠ 0 := hε.2
    have hmul : ε * (a₂ + ε * a₃ + ε ^ 2 * a₄) = 0 := by
      have h' := h1 ε hε
      rw [ha₁] at h'
      linarith [show a₂ * ε + ε ^ 2 * a₃ + ε ^ 3 * a₄ =
        ε * (a₂ + ε * a₃ + ε ^ 2 * a₄) by ring]
    have hlin := (mul_eq_zero.mp hmul).resolve_left hε0
    linarith
  have ha₂ : a₂ = 0 := poly_const_zero_of_ball hr h2
  exact ⟨ha₀, ha₁, ha₂⟩

/-- Extraction of the $O(1)$ (`\ref{5a}`), $O(\epsilon)$ (`\ref{5b}`), and $O(\epsilon^2)$
(`\ref{5c}`) Chapman–Enskog equations from the Taylor-expanded discrete BGK step (Eq. 783)
holding across a punctured neighborhood of $\epsilon = 0$. -/
theorem ce_taylor_hierarchy_from_bgk_residual
    {τ δt hEq h0 h1 h2 H1 H2 Htilde2 dt1H0 dt2H0 D1H1 D1sqH0 r : ℝ}
    (hτ : τ ≠ 0) (hδt : δt ≠ 0) (hr : 0 < r)
    (htaylor : ∀ ε ∈ ball (0 : ℝ) r \ {0},
      ε * dt1H0 + ε ^ 2 * (dt2H0 + D1H1 + (δt / 2) * D1sqH0) +
        ε ^ 3 * (dt2H0 + (δt / 2) * (dt1H0 + dt2H0)) +
        ε ^ 4 * ((δt / 2) * dt2H0) =
      -(1 / (τ * δt)) * ((h0 + ε * h1 + ε ^ 2 * h2) - hEq) +
        (1 - 1 / (2 * τ)) * (ε * H1 + ε ^ 2 * H2) + ε ^ 2 * Htilde2) :
    h0 = hEq ∧
      dt1H0 = -(1 / (τ * δt)) * h1 + (1 - 1 / (2 * τ)) * H1 ∧
      dt2H0 + D1H1 + (δt / 2) * D1sqH0 =
        -(1 / (τ * δt)) * h2 + (1 - 1 / (2 * τ)) * H2 + Htilde2 := by
  have hpoly : ∀ ε ∈ ball (0 : ℝ) r \ {0},
      (1 / (τ * δt)) * (h0 - hEq) +
        ε * (dt1H0 + (1 / (τ * δt)) * h1 - (1 - 1 / (2 * τ)) * H1) +
        ε ^ 2 * (dt2H0 + D1H1 + (δt / 2) * D1sqH0 +
          (1 / (τ * δt)) * h2 - (1 - 1 / (2 * τ)) * H2 - Htilde2) +
        ε ^ 3 * (dt2H0 + (δt / 2) * (dt1H0 + dt2H0)) +
        ε ^ 4 * ((δt / 2) * dt2H0) = 0 := by
    intro ε hε
    rw [← ce_taylor_perturbation_identity τ δt ε hEq h0 h1 h2 H1 H2 Htilde2
      dt1H0 dt2H0 D1H1 D1sqH0]
    exact sub_eq_zero.mpr (htaylor ε hε)
  rcases ce_hierarchy_of_near_zero hr hpoly with ⟨hc0, hc1, hc2⟩
  have hinv_ne : 1 / (τ * δt) ≠ 0 := one_div_ne_zero (mul_ne_zero hτ hδt)
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left hinv_ne), ?_, ?_⟩
  · linarith
  · linarith

end TaylorHierarchy

/-! ### Section A.3: Moment consistency (`\ref{sum}`) and divergence/gradient commutation -/

section MomentCommutation

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-- Macroscopic concentration moment consistency (`\ref{sum}`, Eqs. 775–779):
if the macroscopic recovery relation Eq. (313),
$c_1 = \sum_i h_{1,i} + \frac{\delta t}{2} M_{H_1}$, holds across a punctured neighborhood of
$\epsilon = 0$ with $h_{1,i} = h_{1,i}^{(0)} + \epsilon h_{1,i}^{(1)} + \epsilon^2 h_{1,i}^{(2)}$,
$\sum_i h_{1,i}^{(0)} = c_1$, and $M_{H_1} = \epsilon M_{H_1}^{(1)} + \epsilon^2 M_{H_1}^{(2)}$,
then $\sum_i h_{1,i}^{(1)} = -\frac{\delta t}{2} M_{H_1}^{(1)}$ and
$\sum_i h_{1,i}^{(2)} = -\frac{\delta t}{2} M_{H_1}^{(2)}$. -/
theorem ce_macro_moment_consistency {δt c₁ MH1_1 MH1_2 r : ℝ} (hr : 0 < r)
    (h0 h1 h2 : ι → ℝ) (hsum0 : ∑ i, h0 i = c₁)
    (hmacro : ∀ ε ∈ ball (0 : ℝ) r \ {0},
      c₁ = (∑ i, (h0 i + ε * h1 i + ε ^ 2 * h2 i)) +
        (δt / 2) * (ε * MH1_1 + ε ^ 2 * MH1_2)) :
    (∑ i, h1 i) = -(δt / 2) * MH1_1 ∧ (∑ i, h2 i) = -(δt / 2) * MH1_2 := by
  have hpoly : ∀ ε ∈ ball (0 : ℝ) r \ {0},
      (0 : ℝ) + ε * ((∑ i, h1 i) + (δt / 2) * MH1_1) +
        ε ^ 2 * ((∑ i, h2 i) + (δt / 2) * MH1_2) + ε ^ 3 * 0 + ε ^ 4 * 0 = 0 := by
    intro ε hε
    have hm := hmacro ε hε
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum0] at hm
    linarith
  rcases ce_hierarchy_of_near_zero hr hpoly with ⟨_, hc1, hc2⟩
  exact ⟨by linarith, by linarith⟩

/-- Euclidean calculus commutation of the first-order convective operator
$D_{1i} = \partial_{t_1} + \mathbf{c}_i \cdot \nabla_1$ with velocity summation:
$\sum_i D_{1i} f_i = \partial_{t_1}\left(\sum_i f_i\right)
+ \nabla_1 \cdot \left(\sum_i f_i \mathbf{c}_i\right)$. -/
theorem sum_ceConvectiveOp_eq
    (f : ι → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t₁ t₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d))
    (hft : ∀ i, DifferentiableAt ℝ (fun s ↦ f i s t₂ x₁) t₁)
    (hfx : ∀ i, DifferentiableAt ℝ (f i t₁ t₂) x₁) :
    ∑ i, ceConvectiveOp L i (f i) t₁ t₂ x₁ =
      dt1Scalar (fun s r y ↦ ∑ i, f i s r y) t₁ t₂ x₁ +
        div1Vec (fun s r y ↦ ∑ i, f i s r y • L.vel i) t₁ t₂ x₁ := by
  have hdt : dt1Scalar (fun s r y ↦ ∑ i, f i s r y) t₁ t₂ x₁ =
      ∑ i, dt1Scalar (f i) t₁ t₂ x₁ := by
    have hfn : (fun s ↦ ∑ i, f i s t₂ x₁) = ∑ i, fun s ↦ f i s t₂ x₁ := by
      ext s; simp
    simp only [dt1Scalar_def, hfn]
    exact deriv_sum fun i _ ↦ hft i
  have hdiv : div1Vec (fun s r y ↦ ∑ i, f i s r y • L.vel i) t₁ t₂ x₁ =
      ∑ i, inner ℝ (L.vel i) (grad1Scalar (f i) t₁ t₂ x₁) := by
    have hsmul : ∀ i,
        TauCeti.PDE.pointwiseDiv (fun y ↦ f i t₁ t₂ y • L.vel i) x₁ =
          inner ℝ (L.vel i) (grad1Scalar (f i) t₁ t₂ x₁) := by
      intro i
      have hconst : (fun _ : EuclideanSpace ℝ (Fin d) ↦ L.vel i) = Function.const _ (L.vel i) :=
        rfl
      have hdiff_c : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ L.vel i) x₁ := by
        rw [hconst]; exact differentiableAt_const (L.vel i)
      have hdiff_sm : DifferentiableAt ℝ (fun y ↦ f i t₁ t₂ y • L.vel i) x₁ :=
        (hfx i).smul_const (L.vel i)
      rw [TauCeti.PDE.pointwiseDiv_apply,
        ← PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hdiff_sm,
        PaperLib.Analysis.PDE.spatialDiv_smul (hfx i) hdiff_c,
        PaperLib.Analysis.PDE.spatialGrad_eq_gradient,
        PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hdiff_c, hconst, fderiv_const,
        Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero, mul_zero, add_zero,
        real_inner_comm, grad1Scalar_def]
    have hdiff_term : ∀ i, DifferentiableAt ℝ (fun y ↦ f i t₁ t₂ y • L.vel i) x₁ :=
      fun i ↦ (hfx i).smul_const (L.vel i)
    have hfderiv_sum : fderiv ℝ (fun y ↦ ∑ i, f i t₁ t₂ y • L.vel i) x₁ =
        ∑ i, fderiv ℝ (fun y ↦ f i t₁ t₂ y • L.vel i) x₁ := by
      have hfn : (fun y ↦ ∑ i, f i t₁ t₂ y • L.vel i) =
          ∑ i, fun y ↦ f i t₁ t₂ y • L.vel i := by
        ext y; simp
      rw [hfn]
      exact fderiv_sum fun i _ ↦ hdiff_term i
    simp only [div1Vec_def, TauCeti.PDE.pointwiseDiv_apply, hfderiv_sum,
      ContinuousLinearMap.toLinearMap_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [TauCeti.PDE.pointwiseDiv_apply] using hsmul i
  simp only [ceConvectiveOp_def, Finset.sum_add_distrib, hdt, hdiv]

/-- Zeroth-moment evaluation of $D_{1i} h_{1,i}^{(0)}$ at equilibrium
$h_{1,i}^{(0)} = h_{1,i}^{\mathrm{eq}}$:
$\sum_i D_{1i} h_{1,i}^{\mathrm{eq}} = \partial_{t_1} c_1 + \nabla_1 \cdot (c_1 \mathbf{u})$. -/
theorem sum_ceConvectiveOp_twoScalarEq1
    (c₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (hft : ∀ i, DifferentiableAt ℝ (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i) t₁)
    (hfx : ∀ i, DifferentiableAt ℝ (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁) :
    ∑ i, ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i) t₁ t₂ x₁ =
      dt1Scalar c₁ t₁ t₂ x₁ + div1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁ := by
  rw [sum_ceConvectiveOp_eq L _ t₁ t₂ x₁ hft hfx]
  simp only [sum_twoScalarEq1, sum_twoScalarEq1_smul_vel]

/-- First-moment evaluation of $\mathbf{c}_i D_{1i} h_{1,i}^{(0)}$ at equilibrium
$h_{1,i}^{(0)} = h_{1,i}^{\mathrm{eq}}$:
$\sum_i \mathbf{c}_i D_{1i} h_{1,i}^{\mathrm{eq}}
= \partial_{t_1}(c_1 \mathbf{u}) + c_s^2 \nabla_1 c_1$. -/
theorem sum_vel_smul_ceConvectiveOp_twoScalarEq1
    (c₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (hft : ∀ i, DifferentiableAt ℝ (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i) t₁)
    (hfx : ∀ i, DifferentiableAt ℝ (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁)
    (hc₁_x : DifferentiableAt ℝ (c₁ t₁ t₂) x₁)
    (hcu_t : DifferentiableAt ℝ (fun s ↦ c₁ s t₂ x₁ • u s t₂ x₁) t₁) :
    ∑ i, ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i) t₁ t₂ x₁ •
        L.vel i =
      dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁ +
        (L.soundSpeed ^ 2) • grad1Scalar c₁ t₁ t₂ x₁ := by
  ext α
  have hcoord : ∀ i,
      (ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i) t₁ t₂ x₁ •
        L.vel i) α =
      deriv (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i * L.vel i α) t₁ +
        ∑ β : Fin d, PaperLib.Analysis.PDE.partialDeriv β
          (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * L.vel i α * L.vel i β) x₁ := by
    intro i
    simp only [ceConvectiveOp_def, PiLp.smul_apply, smul_eq_mul, dt1Scalar_def, grad1Scalar_def]
    have hdt_i : deriv (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i) t₁ * L.vel i α =
        deriv (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i * L.vel i α) t₁ := by
      have hd : HasDerivAt (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i * L.vel i α)
          (deriv (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i) t₁ * L.vel i α) t₁ :=
        (hft i).hasDerivAt.mul_const (L.vel i α)
      exact hd.deriv.symm
    have hgrad_i : inner ℝ (L.vel i)
          (∇ (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁) * L.vel i α =
        ∑ β : Fin d, PaperLib.Analysis.PDE.partialDeriv β
          (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * L.vel i α * L.vel i β) x₁ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hcomp_β : (∇ (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁) β =
          PaperLib.Analysis.PDE.partialDeriv β
            (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁ := by
        rw [← PaperLib.Analysis.PDE.spatialGrad_eq_gradient,
          PaperLib.Analysis.PDE.spatialGrad_apply]
      have hp_mul : PaperLib.Analysis.PDE.partialDeriv β
            (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * L.vel i α * L.vel i β) x₁ =
          PaperLib.Analysis.PDE.partialDeriv β
            (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁ *
            (L.vel i α * L.vel i β) := by
        have hfn : (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * L.vel i α * L.vel i β) =
            fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * (L.vel i α * L.vel i β) := by
          ext y; ring
        have hc_diff : DifferentiableAt ℝ
            (fun _ : EuclideanSpace ℝ (Fin d) ↦ L.vel i α * L.vel i β) x₁ :=
          differentiableAt_const (c := L.vel i α * L.vel i β)
        rw [hfn, PaperLib.Analysis.PDE.partialDeriv_fun_mul β (hfx i) hc_diff,
          PaperLib.Analysis.PDE.partialDeriv_const, mul_zero, add_zero]
      rw [star_trivial, hcomp_β, hp_mul]
      ring
    rw [add_mul, hdt_i, hgrad_i]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    hcoord, Finset.sum_add_distrib]
  have hsum_dt : ∑ i, deriv (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i * L.vel i α) t₁ =
      dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁ α := by
    rw [← deriv_sum fun i _ ↦ (hft i).mul_const (L.vel i α)]
    have hmom : (∑ i, fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i * L.vel i α) =
        fun s ↦ (c₁ s t₂ x₁ • u s t₂ x₁) α := by
      ext s
      simp only [Finset.sum_apply]
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α)
        (sum_twoScalarEq1_smul_vel L (c₁ s t₂ x₁) (u s t₂ x₁))
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h
    rw [hmom, dt1Vec_def]
    have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ v α)
        (PiLp.proj (𝕜 := ℝ) (2 : ENNReal) (fun _ : Fin d ↦ ℝ) α) (c₁ t₁ t₂ x₁ • u t₁ t₂ x₁) :=
      (PiLp.proj (𝕜 := ℝ) (2 : ENNReal) (fun _ : Fin d ↦ ℝ) α).hasFDerivAt
    have hcomp := (hproj.comp t₁ hcu_t.hasFDerivAt).hasDerivAt
    change HasDerivAt (fun s ↦ (c₁ s t₂ x₁ • u s t₂ x₁) α) _ t₁ at hcomp
    rw [hcomp.deriv]
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  have hsum_sp : ∑ i, ∑ β : Fin d, PaperLib.Analysis.PDE.partialDeriv β
        (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * L.vel i α * L.vel i β) x₁ =
      L.soundSpeed ^ 2 * grad1Scalar c₁ t₁ t₂ x₁ α := by
    rw [Finset.sum_comm]
    have hβ : ∀ β : Fin d,
        ∑ i, PaperLib.Analysis.PDE.partialDeriv β
          (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * L.vel i α * L.vel i β) x₁ =
        if α = β then
          L.soundSpeed ^ 2 * PaperLib.Analysis.PDE.partialDeriv β (c₁ t₁ t₂) x₁
        else 0 := by
      intro β
      have hdiff_i : ∀ i, DifferentiableAt ℝ
          (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * L.vel i α * L.vel i β) x₁ :=
        fun i ↦ ((hfx i).mul_const _).mul_const _
      rw [← PaperLib.Analysis.PDE.partialDeriv_sum Finset.univ β fun i _ ↦ hdiff_i i]
      have hmom_β : (fun y ↦ ∑ i,
            twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i * L.vel i α * L.vel i β) =
          fun y ↦ if α = β then L.soundSpeed ^ 2 * c₁ t₁ t₂ y else 0 := by
        ext y
        exact sum_twoScalarEq1_mul_vel_coord L (c₁ t₁ t₂ y) (u t₁ t₂ y) α β
      rw [hmom_β]
      split_ifs with hαβ
      · exact PaperLib.Analysis.PDE.partialDeriv_const_smul β (L.soundSpeed ^ 2) hc₁_x
      · exact PaperLib.Analysis.PDE.partialDeriv_const β 0 x₁
    simp_rw [hβ, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hcomp_α :
        grad1Scalar c₁ t₁ t₂ x₁ α = PaperLib.Analysis.PDE.partialDeriv α (c₁ t₁ t₂) x₁ := by
      rw [grad1Scalar_def, ← PaperLib.Analysis.PDE.spatialGrad_eq_gradient,
        PaperLib.Analysis.PDE.spatialGrad_apply]
    rw [hcomp_α]
  rw [hsum_dt, hsum_sp]

end MomentCommutation

/-! ### Section A.4: $O(\epsilon)$ continuity, local gradients, and $O(\epsilon^2)$ recovery -/

section ChapmanEnskogRecovery

variable {d : ℕ} {ι : Type*} [Fintype ι] (L : DiscreteVelocityLattice d ι)

/-- Order-$O(\epsilon)$ macroscopic continuity equation (`\ref{1epsilon}`, line 799):
summing Eq. (`\ref{5b}`) over $i$ using $h_{1,i}^{(0)} = h_{1,i}^{\mathrm{eq}}$ (`\ref{5a}`)
and the moment conditions (`\ref{sum}`) yields
$\partial_{t_1} c_1 + \nabla_1 \cdot (c_1 \mathbf{u}) = M_{H_1}^{(1)}$. -/
theorem ce_order_one_continuity {τh₁ δt MH1_1 : ℝ} (hτ : τh₁ ≠ 0) (hδt : δt ≠ 0)
    (c₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h1 H1_1 : ι → ℝ) (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (hft : ∀ i, DifferentiableAt ℝ (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i) t₁)
    (hfx : ∀ i, DifferentiableAt ℝ (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁)
    (h5b : ∀ i, ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i)
        t₁ t₂ x₁ = -(1 / (τh₁ * δt)) * h1 i + (1 - 1 / (2 * τh₁)) * H1_1 i)
    (hsum_h1 : ∑ i, h1 i = -(δt / 2) * MH1_1)
    (hsum_H1 : ∑ i, H1_1 i = MH1_1) :
    dt1Scalar c₁ t₁ t₂ x₁ + div1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁ = MH1_1 := by
  rw [← sum_ceConvectiveOp_twoScalarEq1 L c₁ u t₁ t₂ x₁ hft hfx]
  simp_rw [h5b, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_h1, hsum_H1]
  field_simp [hτ, hδt]
  ring

/-- Exact local LB gradient recovery for species 1 (`\ref{39}`a, Eq. 339):
from Eq. (`\ref{23}`) ($\mathbf{c}_i h_{1,i}^{(1)} = \tau_{h_1}\delta t[-\mathbf{c}_i D_{1i}
h_{1,i}^{(0)} + (1 - \frac{1}{2\tau_{h_1}})\mathbf{c}_i H_{1,i}^{(1)}]$) and the first-order
expansion $h_{1,i} = h_{1,i}^{\mathrm{eq}} + \epsilon h_{1,i}^{(1)}$ with
$\partial_t(c_1\mathbf{u}) = \epsilon \partial_{t_1}(c_1\mathbf{u})$,
$\mathbf{n}_{\mathrm{src}} = \epsilon \mathbf{n}_1$ ($H_{1,i} = \epsilon H_{1,i}^{(1)}$), and
$\nabla c_1 = \epsilon \nabla_1 c_1$, `localGradC1` recovers $\nabla c_1$ identically. -/
theorem ce_local_grad_c1_exact {τh₁ δt ε W φ A Dm KEq : ℝ}
    (hτ : τh₁ ≠ 0) (hδt : δt ≠ 0)
    (c₁ c₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n n₁ dtC₁U : EuclideanSpace ℝ (Fin d)) (h1 : ι → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (hft : ∀ i, DifferentiableAt ℝ (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i) t₁)
    (hfx : ∀ i, DifferentiableAt ℝ (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁)
    (hc₁_x : DifferentiableAt ℝ (c₁ t₁ t₂) x₁)
    (hcu_t : DifferentiableAt ℝ (fun s ↦ c₁ s t₂ x₁ • u s t₂ x₁) t₁)
    (hdtCU : dtC₁U = ε • dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁)
    (hn : n = ε • n₁)
    (h5b : ∀ i, ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i)
        t₁ t₂ x₁ =
      -(1 / (τh₁ * δt)) * h1 i +
        (1 - 1 / (2 * τh₁)) *
          twoScalarSource1 L (dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁) n₁
            W φ (c₁ t₁ t₂ x₁) (c₂ t₁ t₂ x₁) A Dm KEq i) :
    localGradC1 L τh₁ δt W φ (c₁ t₁ t₂ x₁)
      (fun i ↦ twoScalarEq1 L (c₁ t₁ t₂ x₁) (u t₁ t₂ x₁) i + ε * h1 i)
      (u t₁ t₂ x₁) dtC₁U n =
      ε • grad1Scalar c₁ t₁ t₂ x₁ := by
  have hh1_vel : ∑ i, h1 i • L.vel i =
      -(δt / 2) • dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁ -
        (τh₁ * δt * L.soundSpeed ^ 2) • grad1Scalar c₁ t₁ t₂ x₁ +
        bgkDiffusivity τh₁ δt L.soundSpeed • (((4 * (1 - φ) * c₁ t₁ t₂ x₁) / W) • n₁) := by
    have h23 : ∀ i, h1 i • L.vel i =
        (τh₁ * δt) •
          (-(ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i)
              t₁ t₂ x₁ • L.vel i) +
            (1 - 1 / (2 * τh₁)) •
              (twoScalarSource1 L (dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁) n₁
                W φ (c₁ t₁ t₂ x₁) (c₂ t₁ t₂ x₁) A Dm KEq i • L.vel i)) := by
      intro i
      have hi : h1 i = (τh₁ * δt) *
          (-ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i) t₁ t₂ x₁ +
            (1 - 1 / (2 * τh₁)) *
              twoScalarSource1 L (dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁) n₁
                W φ (c₁ t₁ t₂ x₁) (c₂ t₁ t₂ x₁) A Dm KEq i) := by
        have h := h5b i
        field_simp [hτ, hδt] at h ⊢
        linarith
      rw [hi, mul_smul]
      congr 1
      rw [add_smul, neg_smul, mul_smul]
    simp_rw [h23, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.smul_sum,
      sum_vel_smul_ceConvectiveOp_twoScalarEq1 L c₁ u t₁ t₂ x₁ hft hfx hc₁_x hcu_t,
      sum_twoScalarSource1_smul_vel]
    ext α
    simp only [bgkDiffusivity_def, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hτ]
    ring
  rw [localGradC1_def]
  have hsum_h : ∑ i, (twoScalarEq1 L (c₁ t₁ t₂ x₁) (u t₁ t₂ x₁) i + ε * h1 i) • L.vel i =
      c₁ t₁ t₂ x₁ • u t₁ t₂ x₁ + ε • ∑ i, h1 i • L.vel i := by
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      sum_twoScalarEq1_smul_vel]
  rw [hsum_h, hh1_vel, hdtCU, hn]
  ext α
  simp only [bgkDiffusivity_def, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hτ, hδt, L.soundSpeed_pos.ne']
  ring

/-- Exact local LB gradient recovery for species 2 (`\ref{39}`b, Eq. 342):
analogous to `ce_local_grad_c1_exact` with opposite interfacial sharpening sign, `localGradC2`
recovers $\nabla c_2 = \epsilon \nabla_1 c_2$ identically. -/
theorem ce_local_grad_c2_exact {τh₂ δt ε W φ A Dm KEq : ℝ}
    (hτ : τh₂ ≠ 0) (hδt : δt ≠ 0)
    (c₁ c₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n n₁ dtC₂U : EuclideanSpace ℝ (Fin d)) (h1 : ι → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (hft : ∀ i, DifferentiableAt ℝ (fun s ↦ twoScalarEq2 L (c₂ s t₂ x₁) (u s t₂ x₁) i) t₁)
    (hfx : ∀ i, DifferentiableAt ℝ (fun y ↦ twoScalarEq2 L (c₂ t₁ t₂ y) (u t₁ t₂ y) i) x₁)
    (hc₂_x : DifferentiableAt ℝ (c₂ t₁ t₂) x₁)
    (hcu_t : DifferentiableAt ℝ (fun s ↦ c₂ s t₂ x₁ • u s t₂ x₁) t₁)
    (hdtCU : dtC₂U = ε • dt1Vec (fun s r y ↦ c₂ s r y • u s r y) t₁ t₂ x₁)
    (hn : n = ε • n₁)
    (h5b : ∀ i, ceConvectiveOp L i (fun s r y ↦ twoScalarEq2 L (c₂ s r y) (u s r y) i)
        t₁ t₂ x₁ =
      -(1 / (τh₂ * δt)) * h1 i +
        (1 - 1 / (2 * τh₂)) *
          twoScalarSource2 L (dt1Vec (fun s r y ↦ c₂ s r y • u s r y) t₁ t₂ x₁) n₁
            W φ (c₁ t₁ t₂ x₁) (c₂ t₁ t₂ x₁) A Dm KEq i) :
    localGradC2 L τh₂ δt W φ (c₂ t₁ t₂ x₁)
      (fun i ↦ twoScalarEq2 L (c₂ t₁ t₂ x₁) (u t₁ t₂ x₁) i + ε * h1 i)
      (u t₁ t₂ x₁) dtC₂U n =
      ε • grad1Scalar c₂ t₁ t₂ x₁ := by
  have hh1_vel : ∑ i, h1 i • L.vel i =
      -(δt / 2) • dt1Vec (fun s r y ↦ c₂ s r y • u s r y) t₁ t₂ x₁ -
        (τh₂ * δt * L.soundSpeed ^ 2) • grad1Scalar c₂ t₁ t₂ x₁ -
        bgkDiffusivity τh₂ δt L.soundSpeed • (((4 * φ * c₂ t₁ t₂ x₁) / W) • n₁) := by
    have h23 : ∀ i, h1 i • L.vel i =
        (τh₂ * δt) •
          (-(ceConvectiveOp L i (fun s r y ↦ twoScalarEq2 L (c₂ s r y) (u s r y) i)
              t₁ t₂ x₁ • L.vel i) +
            (1 - 1 / (2 * τh₂)) •
              (twoScalarSource2 L (dt1Vec (fun s r y ↦ c₂ s r y • u s r y) t₁ t₂ x₁) n₁
                W φ (c₁ t₁ t₂ x₁) (c₂ t₁ t₂ x₁) A Dm KEq i • L.vel i)) := by
      intro i
      have hi : h1 i = (τh₂ * δt) *
          (-ceConvectiveOp L i (fun s r y ↦ twoScalarEq2 L (c₂ s r y) (u s r y) i) t₁ t₂ x₁ +
            (1 - 1 / (2 * τh₂)) *
              twoScalarSource2 L (dt1Vec (fun s r y ↦ c₂ s r y • u s r y) t₁ t₂ x₁) n₁
                W φ (c₁ t₁ t₂ x₁) (c₂ t₁ t₂ x₁) A Dm KEq i) := by
        have h := h5b i
        field_simp [hτ, hδt] at h ⊢
        linarith
      rw [hi, mul_smul]
      congr 1
      rw [add_smul, neg_smul, mul_smul]
    have heq2 : ∀ i, (fun s r y ↦ twoScalarEq2 L (c₂ s r y) (u s r y) i) =
        fun s r y ↦ twoScalarEq1 L (c₂ s r y) (u s r y) i := fun _ ↦ rfl
    simp_rw [h23, heq2, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.smul_sum,
      sum_vel_smul_ceConvectiveOp_twoScalarEq1 L c₂ u t₁ t₂ x₁ hft hfx hc₂_x hcu_t,
      sum_twoScalarSource2_smul_vel]
    ext α
    simp only [bgkDiffusivity_def, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hτ]
    ring
  rw [localGradC2_def]
  have hsum_h : ∑ i, (twoScalarEq2 L (c₂ t₁ t₂ x₁) (u t₁ t₂ x₁) i + ε * h1 i) • L.vel i =
      c₂ t₁ t₂ x₁ • u t₁ t₂ x₁ + ε • ∑ i, h1 i • L.vel i := by
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      sum_twoScalarEq2_smul_vel]
  rw [hsum_h, hh1_vel, hdtCU, hn]
  ext α
  simp only [bgkDiffusivity_def, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hτ, hδt, L.soundSpeed_pos.ne']
  ring

/-- Elimination of $\frac{\delta t}{2} D_{1i}^2 h_{1,i}^{(0)}$ between Eq. (`\ref{21}`)
and Eq. (`\ref{5c}`) to obtain Eq. (`\ref{19}`):
$\partial_{t_2} h_{1,i}^{(0)} + (1 - \frac{1}{2\tau_{h_1}}) D_{1i} h_{1,i}^{(1)}
+ \frac{\delta t}{2}(1 - \frac{1}{2\tau_{h_1}}) D_{1i} H_{1,i}^{(1)}
= -\frac{1}{\tau_{h_1}\delta t} h_{1,i}^{(2)} + (1 - \frac{1}{2\tau_{h_1}}) H_{1,i}^{(2)}
+ \widetilde{H}_{1,i}^{(2)}$. -/
theorem ce_second_convective_elimination
    {τ δt dt2H0 D1H1 D1sqH0 D1S1 h2 H2 Htilde2 : ℝ}
    (h5c : dt2H0 + D1H1 + (δt / 2) * D1sqH0 =
      -(1 / (τ * δt)) * h2 + (1 - 1 / (2 * τ)) * H2 + Htilde2)
    (h21 : (δt / 2) * D1sqH0 =
      -(1 / (2 * τ)) * D1H1 + (δt / 2) * (1 - 1 / (2 * τ)) * D1S1) :
    dt2H0 + (1 - 1 / (2 * τ)) * D1H1 + (δt / 2) * (1 - 1 / (2 * τ)) * D1S1 =
      -(1 / (τ * δt)) * h2 + (1 - 1 / (2 * τ)) * H2 + Htilde2 := by
  linarith

/-- Pointwise substitution of Eq. (`\ref{23}`) into Eq. (`\ref{19}`) to obtain
Eq. (`\ref{24}`):
$\partial_{t_2} h_{1,i}^{(0)} = \nabla_1 \cdot \left[(\tau_{h_1} - \frac{1}{2})\delta t
(\mathbf{c}_i D_{1i} h_{1,i}^{(0)} - \mathbf{c}_i H_{1,i}^{(1)})\right]
- \frac{1}{\tau_{h_1}\delta t} h_{1,i}^{(2)} + (1 - \frac{1}{2\tau_{h_1}}) H_{1,i}^{(2)}
+ \widetilde{H}_{1,i}^{(2)}$. -/
theorem ce_order_two_pointwise
    {τ δt dt2H0 divCH1 divCH0 divCS1 h2 H2 Htilde2 : ℝ} (hτ : τ ≠ 0)
    (h19 : dt2H0 + (1 - 1 / (2 * τ)) * divCH1 + (δt / 2) * (1 - 1 / (2 * τ)) * divCS1 =
      -(1 / (τ * δt)) * h2 + (1 - 1 / (2 * τ)) * H2 + Htilde2)
    (h23 : divCH1 = τ * δt * (-divCH0 + (1 - 1 / (2 * τ)) * divCS1)) :
    dt2H0 = ((τ - 1 / 2) * δt) * (divCH0 - divCS1) -
      (1 / (τ * δt)) * h2 + (1 - 1 / (2 * τ)) * H2 + Htilde2 := by
  rw [h23] at h19
  have hcancel : (1 - 1 / (2 * τ)) * (τ * δt * (-divCH0 + (1 - 1 / (2 * τ)) * divCS1)) +
      (δt / 2) * (1 - 1 / (2 * τ)) * divCS1 =
      -((τ - 1 / 2) * δt) * (divCH0 - divCS1) := by
    field_simp [hτ]
    ring
  linarith

/-- Order-$O(\epsilon^2)$ macroscopic species-1 equation (`\ref{2epsilon}`, line 822):
summing Eq. (`\ref{19}`) over $i$ using `sum_ceConvectiveOp_eq`, the moment conditions
(`\ref{sum}`), and the cancellation of $\partial_{t_1}(c_1 \mathbf{u})$ between
$\sum_i \mathbf{c}_i D_{1i} h_{1,i}^{(0)}$ and $\sum_i \mathbf{c}_i H_{1,i}^{(1)}$ yields
$\partial_{t_2} c_1 = \nabla_1 \cdot \left[D_1 \left(\nabla_1 c_1
- \frac{4(1-\phi)c_1}{W}\mathbf{n}_1\right)\right] + M_{H_1}^{(2)}
- D_m \nabla_1 \phi \cdot \nabla_1(c_1 + K_{\mathrm{eq}} c_2)$
with diffusivity $D_1 = \delta t(\tau_{h_1} - \frac{1}{2})c_s^2$. -/
theorem ce_order_two_macro {τh₁ δt W φ A Dm KEq MH1_2 : ℝ}
    (hτ : τh₁ ≠ 0) (hδt : δt ≠ 0)
    (c₁ c₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n₁ gradPhi1 gradComb1 : EuclideanSpace ℝ (Fin d))
    (h1 h2 H2 Htilde2 : ι → ℝ)
    (h1Field H1_1Field : ι → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (h0_ft : ∀ i, DifferentiableAt ℝ (fun s ↦ twoScalarEq1 L (c₁ s t₂ x₁) (u s t₂ x₁) i) t₁)
    (h0_ft₂ : ∀ i, DifferentiableAt ℝ (fun s ↦ twoScalarEq1 L (c₁ t₁ s x₁) (u t₁ s x₁) i) t₂)
    (h0_fx : ∀ i, DifferentiableAt ℝ (fun y ↦ twoScalarEq1 L (c₁ t₁ t₂ y) (u t₁ t₂ y) i) x₁)
    (hc₁_x : DifferentiableAt ℝ (c₁ t₁ t₂) x₁)
    (hcu_t : DifferentiableAt ℝ (fun s ↦ c₁ s t₂ x₁ • u s t₂ x₁) t₁)
    (hh1_ft : ∀ i, DifferentiableAt ℝ (fun s ↦ h1Field i s t₂ x₁) t₁)
    (hh1_fx : ∀ i, DifferentiableAt ℝ (h1Field i t₁ t₂) x₁)
    (hH1_ft : ∀ i, DifferentiableAt ℝ (fun s ↦ H1_1Field i s t₂ x₁) t₁)
    (hH1_fx : ∀ i, DifferentiableAt ℝ (H1_1Field i t₁ t₂) x₁)
    (hh1_val : ∀ i, h1Field i t₁ t₂ x₁ = h1 i)
    (hH1_val : ∀ i, H1_1Field i t₁ t₂ x₁ =
      twoScalarSource1 L (dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁) n₁
        W φ (c₁ t₁ t₂ x₁) (c₂ t₁ t₂ x₁) A Dm KEq i)
    (hdt_mom_cancel :
      dt1Scalar (fun s r y ↦ ∑ i, h1Field i s r y) t₁ t₂ x₁ +
        (δt / 2) * dt1Scalar (fun s r y ↦ ∑ i, H1_1Field i s r y) t₁ t₂ x₁ = 0)
    (h5b : ∀ i, ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i)
        t₁ t₂ x₁ =
      -(1 / (τh₁ * δt)) * h1 i + (1 - 1 / (2 * τh₁)) * H1_1Field i t₁ t₂ x₁)
    (h19 : ∀ i,
      dt2Scalar (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i) t₁ t₂ x₁ +
        (1 - 1 / (2 * τh₁)) * ceConvectiveOp L i (h1Field i) t₁ t₂ x₁ +
        (δt / 2) * (1 - 1 / (2 * τh₁)) * ceConvectiveOp L i (H1_1Field i) t₁ t₂ x₁ =
      -(1 / (τh₁ * δt)) * h2 i + (1 - 1 / (2 * τh₁)) * H2 i + Htilde2 i)
    (hsum_h2 : ∑ i, h2 i = -(δt / 2) * MH1_2)
    (hsum_H2 : ∑ i, H2 i = MH1_2)
    (hsum_Htilde2 : ∑ i, Htilde2 i = interfaceGradientSource Dm gradPhi1 gradComb1) :
    let D₁ := bgkDiffusivity τh₁ δt L.soundSpeed
    dt2Scalar c₁ t₁ t₂ x₁ =
      -div1Vec (fun s r y ↦
        (1 - 1 / (2 * τh₁)) •
          ((∑ i, h1Field i s r y • L.vel i) +
            (δt / 2) • ∑ i, H1_1Field i s r y • L.vel i)) t₁ t₂ x₁ +
        MH1_2 + interfaceGradientSource Dm gradPhi1 gradComb1 ∧
      (1 - 1 / (2 * τh₁)) •
        ((∑ i, h1Field i t₁ t₂ x₁ • L.vel i) +
          (δt / 2) • ∑ i, H1_1Field i t₁ t₂ x₁ • L.vel i) =
        -D₁ • (grad1Scalar c₁ t₁ t₂ x₁ - ((4 * (1 - φ) * c₁ t₁ t₂ x₁) / W) • n₁) := by
  intro D₁
  have hflux_pt :
      (1 - 1 / (2 * τh₁)) •
        ((∑ i, h1Field i t₁ t₂ x₁ • L.vel i) +
          (δt / 2) • ∑ i, H1_1Field i t₁ t₂ x₁ • L.vel i) =
      -D₁ • (grad1Scalar c₁ t₁ t₂ x₁ - ((4 * (1 - φ) * c₁ t₁ t₂ x₁) / W) • n₁) := by
    have h23 : ∀ i, h1Field i t₁ t₂ x₁ • L.vel i =
        (τh₁ * δt) •
          (-(ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i)
              t₁ t₂ x₁ • L.vel i) +
            (1 - 1 / (2 * τh₁)) • (H1_1Field i t₁ t₂ x₁ • L.vel i)) := by
      intro i
      have hi : h1Field i t₁ t₂ x₁ = (τh₁ * δt) *
          (-ceConvectiveOp L i (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i) t₁ t₂ x₁ +
            (1 - 1 / (2 * τh₁)) * H1_1Field i t₁ t₂ x₁) := by
        have h := h5b i
        rw [hh1_val i]
        field_simp [hτ, hδt] at h ⊢
        linarith
      rw [hi, mul_smul]
      congr 1
      rw [add_smul, neg_smul, mul_smul]
    have hsum_H1 : ∑ i, H1_1Field i t₁ t₂ x₁ • L.vel i =
        dt1Vec (fun s r y ↦ c₁ s r y • u s r y) t₁ t₂ x₁ +
          (L.soundSpeed ^ 2 * ((4 * (1 - φ) * c₁ t₁ t₂ x₁) / W)) • n₁ := by
      simp_rw [hH1_val, sum_twoScalarSource1_smul_vel]
    simp_rw [h23, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.smul_sum,
      sum_vel_smul_ceConvectiveOp_twoScalarEq1 L c₁ u t₁ t₂ x₁ h0_ft h0_fx hc₁_x hcu_t,
      hsum_H1]
    ext α
    simp only [D₁, bgkDiffusivity_def, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hτ]
    ring
  refine ⟨?_, hflux_pt⟩
  have hsum19 : ∑ i,
      (dt2Scalar (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i) t₁ t₂ x₁ +
        (1 - 1 / (2 * τh₁)) * ceConvectiveOp L i (h1Field i) t₁ t₂ x₁ +
        (δt / 2) * (1 - 1 / (2 * τh₁)) * ceConvectiveOp L i (H1_1Field i) t₁ t₂ x₁) =
      ∑ i, (-(1 / (τh₁ * δt)) * h2 i + (1 - 1 / (2 * τh₁)) * H2 i + Htilde2 i) :=
    Finset.sum_congr rfl fun i _ ↦ h19 i
  have hmul_assoc : ∀ i,
      (δt / 2) * (1 - 1 / (2 * τh₁)) * ceConvectiveOp L i (H1_1Field i) t₁ t₂ x₁ =
      (1 - 1 / (2 * τh₁)) * ((δt / 2) * ceConvectiveOp L i (H1_1Field i) t₁ t₂ x₁) := by
    intro i; ring
  simp_rw [hmul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_ceConvectiveOp_eq L h1Field t₁ t₂ x₁ hh1_ft hh1_fx,
    sum_ceConvectiveOp_eq L H1_1Field t₁ t₂ x₁ hH1_ft hH1_fx,
    hsum_h2, hsum_H2, hsum_Htilde2] at hsum19
  have hdt2_c₁ : ∑ i, dt2Scalar (fun s r y ↦ twoScalarEq1 L (c₁ s r y) (u s r y) i) t₁ t₂ x₁ =
      dt2Scalar c₁ t₁ t₂ x₁ := by
    simp only [dt2Scalar_def]
    rw [← deriv_sum fun i _ ↦ h0_ft₂ i]
    have hsum_fn : (∑ i, fun s ↦ twoScalarEq1 L (c₁ t₁ s x₁) (u t₁ s x₁) i) =
        fun s ↦ c₁ t₁ s x₁ := by
      ext s
      simp [Finset.sum_apply, sum_twoScalarEq1]
    rw [hsum_fn]
  have hdiv_smul :
      div1Vec (fun s r y ↦
        (1 - 1 / (2 * τh₁)) •
          ((∑ i, h1Field i s r y • L.vel i) +
            (δt / 2) • ∑ i, H1_1Field i s r y • L.vel i)) t₁ t₂ x₁ =
      (1 - 1 / (2 * τh₁)) *
        (div1Vec (fun s r y ↦ ∑ i, h1Field i s r y • L.vel i) t₁ t₂ x₁ +
          (δt / 2) * div1Vec (fun s r y ↦ ∑ i, H1_1Field i s r y • L.vel i) t₁ t₂ x₁) := by
    let g1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ∑ i, h1Field i t₁ t₂ y • L.vel i
    let g2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ∑ i, H1_1Field i t₁ t₂ y • L.vel i
    have hf1 : DifferentiableAt ℝ g1 x₁ := by
      have hfn : g1 = ∑ i, fun y ↦ h1Field i t₁ t₂ y • L.vel i := by
        ext y; simp [g1]
      rw [hfn]
      exact DifferentiableAt.sum fun i _ ↦ (hh1_fx i).smul_const (L.vel i)
    have hf2 : DifferentiableAt ℝ g2 x₁ := by
      have hfn : g2 = ∑ i, fun y ↦ H1_1Field i t₁ t₂ y • L.vel i := by
        ext y; simp [g2]
      rw [hfn]
      exact DifferentiableAt.sum fun i _ ↦ (hH1_fx i).smul_const (L.vel i)
    have hsum_diff : DifferentiableAt ℝ (g1 + (δt / 2) • g2) x₁ :=
      hf1.add (hf2.const_smul (δt / 2))
    have houter :
        (fun y ↦ (1 - 1 / (2 * τh₁)) • (g1 y + (δt / 2) • g2 y)) =
        (1 - 1 / (2 * τh₁)) • (g1 + (δt / 2) • g2) := rfl
    change TauCeti.PDE.pointwiseDiv
        (fun y ↦ (1 - 1 / (2 * τh₁)) • (g1 y + (δt / 2) • g2 y)) x₁ =
      (1 - 1 / (2 * τh₁)) *
        (TauCeti.PDE.pointwiseDiv g1 x₁ + (δt / 2) * TauCeti.PDE.pointwiseDiv g2 x₁)
    rw [houter, TauCeti.PDE.pointwiseDiv_apply, fderiv_const_smul hsum_diff,
      ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
      fderiv_add hf1 (hf2.const_smul (δt / 2)), ContinuousLinearMap.toLinearMap_add, map_add,
      fderiv_const_smul hf2, ContinuousLinearMap.toLinearMap_smul, map_smul,
      smul_eq_mul, ← TauCeti.PDE.pointwiseDiv_apply, ← TauCeti.PDE.pointwiseDiv_apply]
  rw [hdt2_c₁] at hsum19
  have hrhs_simp : -(1 / (τh₁ * δt)) * (-(δt / 2) * MH1_2) + (1 - 1 / (2 * τh₁)) * MH1_2 +
      interfaceGradientSource Dm gradPhi1 gradComb1 =
      MH1_2 + interfaceGradientSource Dm gradPhi1 gradComb1 := by
    field_simp [hτ, hδt]
    ring
  rw [hrhs_simp] at hsum19
  rw [hdiv_smul]
  have hcancel_dt :
      (1 - 1 / (2 * τh₁)) *
        (dt1Scalar (fun s r y ↦ ∑ i, h1Field i s r y) t₁ t₂ x₁ +
          div1Vec (fun s r y ↦ ∑ i, h1Field i s r y • L.vel i) t₁ t₂ x₁) +
      (1 - 1 / (2 * τh₁)) * ((δt / 2) *
        (dt1Scalar (fun s r y ↦ ∑ i, H1_1Field i s r y) t₁ t₂ x₁ +
          div1Vec (fun s r y ↦ ∑ i, H1_1Field i s r y • L.vel i) t₁ t₂ x₁)) =
      (1 - 1 / (2 * τh₁)) *
        (div1Vec (fun s r y ↦ ∑ i, h1Field i s r y • L.vel i) t₁ t₂ x₁ +
          (δt / 2) * div1Vec (fun s r y ↦ ∑ i, H1_1Field i s r y • L.vel i) t₁ t₂ x₁) := by
    linear_combination (1 - 1 / (2 * τh₁)) * hdt_mom_cancel
  linarith

/-- Full Chapman–Enskog recovery of the governing species-1 convection-diffusion PDE
(`Eq. 827` / `\ref{two-scalar_1}` / `\ref{1.1}`): combining $\epsilon \times (\ref{1epsilon})$
and $\epsilon^2 \times (\ref{2epsilon})$ via the multiscale temporal and spatial chain rules
(`multiscale_chain_rule_deriv_t`, `multiscale_chain_rule_div_x`) for the macroscopic fields
$\widetilde{c_1}(t, \mathbf{x}) = c_1(\epsilon t, \epsilon^2 t, \epsilon \mathbf{x})$,
$\widetilde{\mathbf{u}}(t, \mathbf{x}) = \mathbf{u}(\epsilon t, \epsilon^2 t, \epsilon \mathbf{x})$,
and diffusive flux $\mathbf{J}_1(t, \mathbf{x}) = \epsilon \mathbf{J}_{1,1}(\epsilon t,
\epsilon^2 t, \epsilon \mathbf{x})$ yields
$\partial_t \widetilde{c_1} + \nabla \cdot (\widetilde{c_1} \widetilde{\mathbf{u}})
= \nabla \cdot \mathbf{J}_1 + (\epsilon M_{H_1}^{(1)} + \epsilon^2 M_{H_1}^{(2)})
+ \epsilon^2 \widetilde{S}_1^{(2)}$. -/
theorem ce_recover_two_scalar_species1 {ε t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (c₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u J₁₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {MH1_1 MH1_2 S1tilde2 : ℝ}
    (hc₁_t : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ c₁ p.1 p.2 (ε • x)) (ε * t, ε ^ 2 * t))
    (hcu_x : DifferentiableAt ℝ
      (fun y ↦ c₁ (ε * t) (ε ^ 2 * t) y • u (ε * t) (ε ^ 2 * t) y) (ε • x))
    (hJ1_x : DifferentiableAt ℝ (J₁₁ (ε * t) (ε ^ 2 * t)) (ε • x))
    (h1eps : dt1Scalar c₁ (ε * t) (ε ^ 2 * t) (ε • x) +
      div1Vec (fun s r y ↦ c₁ s r y • u s r y) (ε * t) (ε ^ 2 * t) (ε • x) = MH1_1)
    (h2eps : dt2Scalar c₁ (ε * t) (ε ^ 2 * t) (ε • x) =
      div1Vec J₁₁ (ε * t) (ε ^ 2 * t) (ε • x) + MH1_2 + S1tilde2) :
    deriv (fun s ↦ c₁ (ε * s) (ε ^ 2 * s) (ε • x)) t +
      TauCeti.PDE.pointwiseDiv
        (fun y ↦ c₁ (ε * t) (ε ^ 2 * t) (ε • y) • u (ε * t) (ε ^ 2 * t) (ε • y)) x =
      TauCeti.PDE.pointwiseDiv (fun y ↦ ε • J₁₁ (ε * t) (ε ^ 2 * t) (ε • y)) x +
        (ε * MH1_1 + ε ^ 2 * MH1_2) + ε ^ 2 * S1tilde2 := by
  have hdt := multiscale_chain_rule_deriv_t hc₁_t
  have hdiv_cu := multiscale_chain_rule_div_x (F := fun s r y ↦ c₁ s r y • u s r y) hcu_x
  have hdiv_J : TauCeti.PDE.pointwiseDiv (fun y ↦ ε • J₁₁ (ε * t) (ε ^ 2 * t) (ε • y)) x =
      ε ^ 2 * div1Vec J₁₁ (ε * t) (ε ^ 2 * t) (ε • x) := by
    have hdiff_s : DifferentiableAt ℝ (fun y ↦ J₁₁ (ε * t) (ε ^ 2 * t) (ε • y)) x := by
      have hs : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ε • y) x :=
        differentiableAt_id.const_smul ε
      exact hJ1_x.comp x hs
    have hfn : (fun y ↦ ε • J₁₁ (ε * t) (ε ^ 2 * t) (ε • y)) =
        ε • fun y ↦ J₁₁ (ε * t) (ε ^ 2 * t) (ε • y) := rfl
    rw [hfn, TauCeti.PDE.pointwiseDiv_apply, fderiv_const_smul hdiff_s,
      ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
      ← TauCeti.PDE.pointwiseDiv_apply, multiscale_chain_rule_div_x hJ1_x]
    ring
  rw [hdt, hdiv_cu, hdiv_J, h2eps]
  linear_combination ε * h1eps

end ChapmanEnskogRecovery

end Papers.arxiv_2402_15752
