module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan C. Muñoz-Sánchez, J. Tomás Lázaro, Julia Hillung, María J. Olmo-Uceda, Josep Sardanyés, and
Santiago F. Elena, "Quasineutral multistability in an epidemiological-like model for
defective-helper betacoronavirus infection in cell cultures", arXiv:2402.08620 (v2),
https://arxiv.org/abs/2402.08620. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_08620.Model
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.Dynamics.Flow.Variational

/-!
# Parameter & Initial-Condition Variational Equations and Fitting Cost Function

This module formalizes:
1. Section 4.4: exact partial derivatives of $\eta(\beta) = B / (1+\beta)$
   and $\kappa(\beta) = 1 + \delta / (1 + \beta)$ with respect to $\beta$, the exact partial
   derivative $\partial F / \partial \beta$ of the vector field $F(x; \beta)$, the full
   six-component non-homogeneous linear variational ODE with respect to $\beta$ proved via
   Schwarz symmetry of second derivatives for $C^2$ ODE solution families (with explicit
   verification of the coefficient discrepancy in the sixth component of the source paper,
   documented in `README.md#formalization-notes`), and local existence of a $C^2$
   parameter-dependent solution family
   satisfying this variational ODE.
2. Appendix B: the first-order homogeneous linear variational
   equation $\frac{d}{dt} \frac{\partial x}{\partial x_0} = DF(x(t; x_0))
   \frac{\partial x}{\partial x_0}$ with initial condition $\frac{\partial x}{\partial x_0}(0) =
   \mathrm{Id}$, rigorously established via `TauCeti.hasDerivAt_fderiv_flowOfLipschitz` for
   globally Lipschitz $C^1$ flows, via Schwarz symmetry for $C^2$ solution families, and directly
   on a local $C^2$ flow of `vectorField p`.
3. Section 4.5: the logistic sigmoidal penalty function
   $\sigma(x; k, x^\ast, p) = p / (1 + e^{-k(x - x^\ast)})$ (with positivity, boundedness in
   $(0, p)$, and strict monotonicity for $k, p > 0$) and the genetic-algorithm objective cost
   function $\mathcal{F}$.

## Main declarations

* **Parameter derivatives with respect to $\beta$**:
  * `etaOfBeta`, `kappaOfBeta`, `hasDerivAt_etaOfBeta`, `hasDerivAt_kappaOfBeta`: exact
    derivatives $\partial \eta / \partial \beta = -B / (1 + \beta)^2$ and
    $\partial \kappa / \partial \beta = -\delta / (1 + \beta)^2$.
  * `vectorFieldOfBeta`, `partialBetaVectorField`, `hasDerivAt_vectorFieldOfBeta`: exact partial
    derivative $\partial F / \partial \beta$ of the six-component vector field $F(x; \beta)$.
  * `betaVariationalRHS`, `betaVariationalRHS_coords`, `hasDerivAt_betaVariational_at`,
    `hasDerivAt_betaVariational_of_family`, `exists_betaVariational_local_solution`:
    decomposition $\partial_\beta F(x; \beta) + DF(x; \beta) \cdot w$, derivation via Schwarz
    mixed-partial symmetry from a $C^2$ solution family of $\dot{x} = F(x; \beta)$, and local
    existence for `vectorFieldOfBeta`.
  * `sourceBetaVarD_discrepancy_witness`: explicit verification that the source's sixth
    variational component (lines 851–852, written using `\etaD = \beta \eta` in place of
    `\delta \eta` and `\alpha \beta (\partial \eta/\partial \beta) C_{DV}/\kappa` in place of
    `\alpha \delta (\partial \eta/\partial \beta) C_{DV}/\kappa`) disagrees with the true
    $\partial_\beta \dot{D}$ whenever $\delta \ne \beta$ and $C_{DV} \ne 0$.
* **Initial-condition variational equation (Appendix B)**:
  * `hasDerivAt_icVariational_of_flowOfLipschitz`: Eq. `\label{VE}` and `\label{VE:ic}` for any
    globally Lipschitz $C^1$ autonomous vector field $f \colon E \to E$ on a Banach space $E$,
    proved directly from `TauCeti.hasDerivAt_fderiv_flowOfLipschitz`.
  * `hasDerivAt_icVariational_at`, `hasDerivAt_icVariational_of_family`,
    `exists_icVariational_local_solution`: Eq. `\label{VE}` and `\label{VE:ic}` proved via
    Schwarz mixed-partial symmetry for $C^2$ solution families of $\dot{x} = f(x)$, and
    instantiated on a local $C^2$ flow of `vectorField p`.
* **Fitting cost function (Section 4.5)**:
  * `sigmoidPenalty`, `sigmoidPenalty_pos`, `sigmoidPenalty_lt`, `sigmoidPenalty_strictMono`:
    properties of $\sigma(x; k, x^\ast, p) = p / (1 + e^{-k(x - x^\ast)})$.
  * `fittingCost`, `fittingCost_def`, `fittingCost_inner_pos`, `fittingCost_of_trajectory_mono`:
    the objective function $\mathcal{F}$ of Eq. (911) and its monotonicity along ODE trajectories.

## Source correspondence

All references are to `MunozLazHillOlmSardElena24_v2.tex`
(`arXiv:2402.08620v2`):
* Section 4.4 (`\label{se:VE:param}`, lines 822–875): `hasDerivAt_etaOfBeta`,
  `hasDerivAt_kappaOfBeta`, `hasDerivAt_vectorFieldOfBeta`, `betaVariationalRHS`,
  `hasDerivAt_betaVariational_of_family`, `exists_betaVariational_local_solution`.
* Section 4.5 (`\label{subsec:fitting}`, lines 909–916): `sigmoidPenalty`, `sigmoidPenalty_pos`,
  `sigmoidPenalty_lt`, `sigmoidPenalty_strictMono`, `fittingCost`,
  `fittingCost_of_trajectory_mono`.
* Appendix B (`\label{appendix:se:VE:wrt:ic}`, Eqs. `\label{VE}`,
  lines 1196–1242): `hasDerivAt_icVariational_of_flowOfLipschitz`,
  `hasDerivAt_icVariational_of_family`, `exists_icVariational_local_solution`.

## Formalization Notes

In Section 4.4, lines 851–852, the macro `\etaD` (defined on line 191 as `\beta \eta`) was
accidentally used instead of `\delta \eta` in the sixth variational equation
$\frac{d}{dt}(\partial D / \partial \beta)$, and $\alpha \beta (\partial \eta/\partial \beta)
C_{DV}/\kappa$ appears where $\alpha \delta (\partial \eta/\partial \beta) C_{DV}/\kappa$ is
required by the product rule on $\alpha \delta \eta C_{DV} / \kappa$. Both the exact derivative
(`hasDerivAt_vectorFieldOfBeta`, `betaVariationalRHS`) and a compiling counterexample showing the
nonzero discrepancy (`sourceBetaVarD_discrepancy_witness`) are proved here. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08620

open Set Filter
open scoped Topology

/-! ### Parameter derivatives and $\beta$-variational ODE (Section 4.4) -/

/-- $\eta$ viewed as a function of $\beta$ for fixed burst size $B$:
$\eta(\beta) = B / (1 + \beta)$. -/
noncomputable def etaOfBeta (B β : ℝ) : ℝ := B / (1 + β)

/-- $\kappa$ viewed as a function of $\beta$ for fixed replicative advantage $\delta$:
$\kappa(\beta) = 1 + \delta / (1 + \beta)$. -/
noncomputable def kappaOfBeta (δ β : ℝ) : ℝ := 1 + δ / (1 + β)

/-- Definitional equation for `etaOfBeta`. -/
lemma etaOfBeta_def (B β : ℝ) : etaOfBeta B β = B / (1 + β) := rfl

/-- Definitional equation for `kappaOfBeta`. -/
lemma kappaOfBeta_def (δ β : ℝ) : kappaOfBeta δ β = 1 + δ / (1 + β) := rfl

/-- Compatibility of `etaOfBeta` with `Params.eta`. -/
@[simp] lemma etaOfBeta_params (p : Params) : etaOfBeta p.B p.β = p.eta := rfl

/-- Compatibility of `kappaOfBeta` with `Params.kappa`. -/
@[simp] lemma kappaOfBeta_params (p : Params) : kappaOfBeta p.δ p.β = p.kappa := rfl

/-- Section 4.4 (line 856): $\frac{\partial \eta}{\partial \beta} = -\frac{B}{(1 + \beta)^2}$
whenever $1 + \beta \ne 0$. -/
theorem hasDerivAt_etaOfBeta (B : ℝ) {β : ℝ} (hβ : 1 + β ≠ 0) :
    HasDerivAt (etaOfBeta B) (-B / (1 + β) ^ 2) β := by
  have h1 : HasDerivAt (fun b : ℝ => 1 + b) 1 β := (hasDerivAt_id β).const_add 1
  have h2 := (hasDerivAt_const β B).div h1 hβ
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => rfl) |>.congr_deriv ?_
  ring

/-- Section 4.4 (line 856): $\frac{\partial \kappa}{\partial \beta} = -\frac{\delta}{(1 + \beta)^2}$
whenever $1 + \beta \ne 0$. -/
theorem hasDerivAt_kappaOfBeta (δ : ℝ) {β : ℝ} (hβ : 1 + β ≠ 0) :
    HasDerivAt (kappaOfBeta δ) (-δ / (1 + β) ^ 2) β := by
  have h1 : HasDerivAt (fun b : ℝ => 1 + b) 1 β := (hasDerivAt_id β).const_add 1
  have h2 := ((hasDerivAt_const β δ).div h1 hβ).const_add 1
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => rfl) |>.congr_deriv ?_
  ring

/-- The six-component ODE vector field $F(x; \beta)$ viewed as a function of $\beta$ (with fixed
$B, \delta, \iota, \alpha$ and state $x$). -/
noncomputable def vectorFieldOfBeta (B δ ι α : ℝ) (x : State) (β : ℝ) : State :=
  let c := stateC x
  let cv := stateCV x
  let cd := stateCD x
  let cdv := stateCDV x
  let v := stateV x
  let d := stateD x
  let η := etaOfBeta B β
  let κ := kappaOfBeta δ β
  mkState
    (-ι * c * (v + d))
    (ι * c * v - cv * (ι * d + α))
    (ι * (c * d - cd * v))
    (ι * (cd * v + cv * d) - α * cdv)
    (α * η * (cv + cdv / κ) - ι * v * (c + cd))
    (α * β * η * (cv + cdv / κ) + α * δ * η * (cdv / κ) - ι * d * (c + cv))

/-- Definitional equation for `vectorFieldOfBeta`. -/
lemma vectorFieldOfBeta_def (B δ ι α : ℝ) (x : State) (β : ℝ) :
    vectorFieldOfBeta B δ ι α x β =
      mkState
        (-ι * stateC x * (stateV x + stateD x))
        (ι * stateC x * stateV x - stateCV x * (ι * stateD x + α))
        (ι * (stateC x * stateD x - stateCD x * stateV x))
        (ι * (stateCD x * stateV x + stateCV x * stateD x) - α * stateCDV x)
        (α * etaOfBeta B β * (stateCV x + stateCDV x / kappaOfBeta δ β) -
          ι * stateV x * (stateC x + stateCD x))
        (α * β * etaOfBeta B β * (stateCV x + stateCDV x / kappaOfBeta δ β) +
          α * δ * etaOfBeta B β * (stateCDV x / kappaOfBeta δ β) -
          ι * stateD x * (stateC x + stateCV x)) := rfl

/-- At `p : Params`, `vectorFieldOfBeta` recovers `vectorField p`. -/
lemma vectorFieldOfBeta_params (p : Params) (x : State) :
    vectorFieldOfBeta p.B p.δ p.ι p.α x p.β = vectorField p x := rfl

/-- Exact explicit partial derivative $\partial_\beta F(x; \beta) \in \mathbb{R}^6$ of the
vector field with respect to $\beta$. Only the $V$- and $D$-components depend explicitly on
$\beta$:
* $(\partial_\beta F)_V = \alpha \eta' (C_V + C_{DV}/\kappa) - (\alpha \eta / \kappa^2) \kappa'
  C_{DV}$,
* $(\partial_\beta F)_D = \alpha (\eta + \beta \eta')(C_V + C_{DV}/\kappa)
  - (\alpha \beta \eta / \kappa^2) C_{DV} \kappa'
  + \alpha \delta \eta' (C_{DV} / \kappa)
  - (\alpha \delta \eta / \kappa^2) C_{DV} \kappa'$,
where $\eta' = -B/(1+\beta)^2$ and $\kappa' = -\delta/(1+\beta)^2$. -/
noncomputable def partialBetaVectorField (B δ α : ℝ) (x : State) (β : ℝ) : State :=
  let cv := stateCV x
  let cdv := stateCDV x
  let η := etaOfBeta B β
  let κ := kappaOfBeta δ β
  let dη := -B / (1 + β) ^ 2
  let dκ := -δ / (1 + β) ^ 2
  mkState 0 0 0 0
    (α * dη * (cv + cdv / κ) - (α * η / κ ^ 2) * dκ * cdv)
    (α * (η + β * dη) * (cv + cdv / κ) - (α * β * η / κ ^ 2) * cdv * dκ +
      α * δ * dη * (cdv / κ) - (α * δ * η / κ ^ 2) * cdv * dκ)

/-- Definitional equation for `partialBetaVectorField`. -/
lemma partialBetaVectorField_def (B δ α : ℝ) (x : State) (β : ℝ) :
    partialBetaVectorField B δ α x β =
      mkState 0 0 0 0
        (α * (-B / (1 + β) ^ 2) * (stateCV x + stateCDV x / kappaOfBeta δ β) -
          (α * etaOfBeta B β / kappaOfBeta δ β ^ 2) * (-δ / (1 + β) ^ 2) * stateCDV x)
        (α * (etaOfBeta B β + β * (-B / (1 + β) ^ 2)) *
            (stateCV x + stateCDV x / kappaOfBeta δ β) -
          (α * β * etaOfBeta B β / kappaOfBeta δ β ^ 2) * stateCDV x * (-δ / (1 + β) ^ 2) +
          α * δ * (-B / (1 + β) ^ 2) * (stateCDV x / kappaOfBeta δ β) -
          (α * δ * etaOfBeta B β / kappaOfBeta δ β ^ 2) * stateCDV x * (-δ / (1 + β) ^ 2)) := rfl

/-- Each coordinate $i \in \{0, \dots, 5\}$ of `vectorFieldOfBeta` has $\beta$-derivative equal
to the $i$-th coordinate of `partialBetaVectorField`. -/
theorem hasDerivAt_vectorFieldOfBeta_coord (B δ ι α : ℝ) (x : State) {β : ℝ}
    (hβ : 1 + β ≠ 0) (hκ : kappaOfBeta δ β ≠ 0) (i : Fin 6) :
    HasDerivAt (fun b => vectorFieldOfBeta B δ ι α x b i)
      (partialBetaVectorField B δ α x β i) β := by
  have hdη := hasDerivAt_etaOfBeta B hβ
  have hdκ := hasDerivAt_kappaOfBeta δ hβ
  have hd_invκ : HasDerivAt (fun b => stateCDV x / kappaOfBeta δ b)
      ((0 * kappaOfBeta δ β - stateCDV x * (-δ / (1 + β) ^ 2)) / kappaOfBeta δ β ^ 2) β :=
    (hasDerivAt_const β (stateCDV x)).div hdκ hκ
  fin_cases i
  · exact hasDerivAt_const β _
  · exact hasDerivAt_const β _
  · exact hasDerivAt_const β _
  · exact hasDerivAt_const β _
  · -- Coordinate 4 (V)
    have hsum : HasDerivAt (fun b => stateCV x + stateCDV x / kappaOfBeta δ b)
        ((0 * kappaOfBeta δ β - stateCDV x * (-δ / (1 + β) ^ 2)) / kappaOfBeta δ β ^ 2) β :=
      hd_invκ.const_add (stateCV x)
    have hprod := ((hdη.const_mul α).mul hsum).sub_const (ι * stateV x * (stateC x + stateCD x))
    refine hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => rfl) |>.congr_deriv ?_
    change α * (-B / (1 + β) ^ 2) * (stateCV x + stateCDV x / kappaOfBeta δ β) +
        α * etaOfBeta B β *
          ((0 * kappaOfBeta δ β - stateCDV x * (-δ / (1 + β) ^ 2)) / kappaOfBeta δ β ^ 2) =
      α * (-B / (1 + β) ^ 2) * (stateCV x + stateCDV x / kappaOfBeta δ β) -
        α * etaOfBeta B β / kappaOfBeta δ β ^ 2 * (-δ / (1 + β) ^ 2) * stateCDV x
    field_simp [hκ]
    ring
  · -- Coordinate 5 (D)
    have hsum : HasDerivAt (fun b => stateCV x + stateCDV x / kappaOfBeta δ b)
        ((0 * kappaOfBeta δ β - stateCDV x * (-δ / (1 + β) ^ 2)) / kappaOfBeta δ β ^ 2) β :=
      hd_invκ.const_add (stateCV x)
    have hβη : HasDerivAt (fun b => b * etaOfBeta B b)
        (1 * etaOfBeta B β + β * (-B / (1 + β) ^ 2)) β :=
      (hasDerivAt_id β).mul hdη
    have hterm1 := (hβη.const_mul α).mul hsum
    have hterm2 := (hdη.const_mul (α * δ)).mul hd_invκ
    have hall := (hterm1.add hterm2).sub_const (ι * stateD x * (stateC x + stateCV x))
    refine hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => ?_) |>.congr_deriv ?_
    · change α * b * etaOfBeta B b * (stateCV x + stateCDV x / kappaOfBeta δ b) +
          α * δ * etaOfBeta B b * (stateCDV x / kappaOfBeta δ b) -
          ι * stateD x * (stateC x + stateCV x) =
        α * (b * etaOfBeta B b) * (stateCV x + stateCDV x / kappaOfBeta δ b) +
          α * δ * etaOfBeta B b * (stateCDV x / kappaOfBeta δ b) -
          ι * stateD x * (stateC x + stateCV x)
      ring
    · change (α * (1 * etaOfBeta B β + β * (-B / (1 + β) ^ 2)) *
            (stateCV x + stateCDV x / kappaOfBeta δ β) +
          α * (β * etaOfBeta B β) *
            ((0 * kappaOfBeta δ β - stateCDV x * (-δ / (1 + β) ^ 2)) / kappaOfBeta δ β ^ 2)) +
          (α * δ * (-B / (1 + β) ^ 2) * (stateCDV x / kappaOfBeta δ β) +
          α * δ * etaOfBeta B β *
            ((0 * kappaOfBeta δ β - stateCDV x * (-δ / (1 + β) ^ 2)) / kappaOfBeta δ β ^ 2)) =
        α * (etaOfBeta B β + β * (-B / (1 + β) ^ 2)) *
            (stateCV x + stateCDV x / kappaOfBeta δ β) -
          α * β * etaOfBeta B β / kappaOfBeta δ β ^ 2 * stateCDV x * (-δ / (1 + β) ^ 2) +
          α * δ * (-B / (1 + β) ^ 2) * (stateCDV x / kappaOfBeta δ β) -
          α * δ * etaOfBeta B β / kappaOfBeta δ β ^ 2 * stateCDV x * (-δ / (1 + β) ^ 2)
      field_simp [hκ]
      ring

/-- The full six-component vector field $F(x; \beta)$ has derivative `partialBetaVectorField`
with respect to $\beta$. -/
theorem hasDerivAt_vectorFieldOfBeta (p : Params) (x : State) :
    HasDerivAt (vectorFieldOfBeta p.B p.δ p.ι p.α x)
      (partialBetaVectorField p.B p.δ p.α x p.β) p.β := by
  have hβ : 1 + p.β ≠ 0 := ne_of_gt p.one_add_β_pos
  have hκ : kappaOfBeta p.δ p.β ≠ 0 := ne_of_gt p.kappa_pos
  have hpi : HasDerivAt (fun b => (EuclideanSpace.equiv (Fin 6) ℝ)
      (vectorFieldOfBeta p.B p.δ p.ι p.α x b))
      ((EuclideanSpace.equiv (Fin 6) ℝ) (partialBetaVectorField p.B p.δ p.α x p.β)) p.β :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_vectorFieldOfBeta_coord p.B p.δ p.ι p.α x hβ hκ i
  have hcomp :=
    (EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      p.β hpi
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b => ?_) |>.congr_deriv ?_
  · simp
  · simp

/-- The right-hand side of the non-homogeneous linear variational ODE with respect to $\beta$:
$\dot{w} = \partial_\beta F(x; \beta) + DF(x; \beta) \cdot w$. -/
noncomputable def betaVariationalRHS (p : Params) (x w : State) : State :=
  partialBetaVectorField p.B p.δ p.α x p.β + jacobianCLM p x w

/-- Definitional equation for `betaVariationalRHS`. -/
lemma betaVariationalRHS_def (p : Params) (x w : State) :
    betaVariationalRHS p x w =
      partialBetaVectorField p.B p.δ p.α x p.β + jacobianCLM p x w := rfl

/-- Explicit six-component verification that `betaVariationalRHS` matches the componentwise
equations of Section 4.4 (lines 828–853), with the corrected $\delta$-coefficients in the
$D$-component. -/
theorem betaVariationalRHS_coords (p : Params) (x w : State) :
    let c := stateC x; let cv := stateCV x; let cd := stateCD x; let cdv := stateCDV x
    let v := stateV x; let d := stateD x
    let wc := stateC w; let wcv := stateCV w; let wcd := stateCD w; let wcdv := stateCDV w
    let wv := stateV w; let wd := stateD w
    let dη := -p.B / (1 + p.β) ^ 2
    let dκ := -p.δ / (1 + p.β) ^ 2
    stateC (betaVariationalRHS p x w) =
      -p.ι * (v + d) * wc - p.ι * c * wv - p.ι * c * wd ∧
    stateCV (betaVariationalRHS p x w) =
      p.ι * v * wc - (p.ι * d + p.α) * wcv + p.ι * c * wv - p.ι * cv * wd ∧
    stateCD (betaVariationalRHS p x w) =
      p.ι * d * wc - p.ι * v * wcd - p.ι * cd * wv + p.ι * c * wd ∧
    stateCDV (betaVariationalRHS p x w) =
      p.ι * d * wcv + p.ι * v * wcd - p.α * wcdv + p.ι * cd * wv + p.ι * cv * wd ∧
    stateV (betaVariationalRHS p x w) =
      (p.α * dη * (cv + cdv / p.kappa) - (p.α * p.eta / p.kappa ^ 2) * dκ * cdv) -
        p.ι * v * wc + p.α * p.eta * wcv - p.ι * v * wcd + (p.α * p.eta / p.kappa) * wcdv -
        p.ι * (c + cd) * wv ∧
    stateD (betaVariationalRHS p x w) =
      (p.α * (p.eta + p.β * dη) * (cv + cdv / p.kappa) -
          (p.α * p.β * p.eta / p.kappa ^ 2) * cdv * dκ +
          p.α * p.δ * dη * (cdv / p.kappa) -
          (p.α * p.δ * p.eta / p.kappa ^ 2) * cdv * dκ) -
        p.ι * d * wc + (p.α * p.β * p.eta - p.ι * d) * wcv +
        ((p.α * p.β * p.eta + p.α * p.δ * p.eta) / p.kappa) * wcdv -
        p.ι * (c + cv) * wd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · have heval : ∀ i : Fin 6, betaVariationalRHS p x w i =
        partialBetaVectorField p.B p.δ p.α x p.β i + jacobianCLM p x w i := fun _ => rfl
    simp only [stateC_eq, stateCV_eq, stateCD_eq, stateCDV_eq, stateV_eq, stateD_eq, heval,
      jacobianCLM_apply, Fin.sum_univ_six, partialBetaVectorField, jacobianMatrix_apply,
      etaOfBeta_params, kappaOfBeta_params, mkState_apply_zero, mkState_apply_one,
      mkState_apply_two, mkState_apply_three, mkState_apply_four, mkState_apply_five,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
      show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
    ring

/-- The literal sixth-component non-homogeneous forcing term printed in Section 4.4 (line 851),
where `\etaD = \beta \eta` and `\alpha \beta (\partial \eta/\partial \beta)` appeared in place
of `\delta \eta` and `\alpha \delta (\partial \eta/\partial \beta)`. -/
noncomputable def sourcePrintedBetaVarDForcing (p : Params) (x : State) : ℝ :=
  let cv := stateCV x
  let cdv := stateCDV x
  let dη := -p.B / (1 + p.β) ^ 2
  let dκ := -p.δ / (1 + p.β) ^ 2
  p.α * (p.eta + p.β * dη) * (cv + cdv / p.kappa) -
    (p.α * p.β * p.eta / p.kappa ^ 2) * cdv * dκ +
    p.α * p.β * dη * (cdv / p.kappa) -
    (p.α * (p.β * p.eta) / p.kappa ^ 2) * cdv * dκ

/-- Definitional equation for `sourcePrintedBetaVarDForcing`. -/
lemma sourcePrintedBetaVarDForcing_def (p : Params) (x : State) :
    sourcePrintedBetaVarDForcing p x =
      p.α * (p.eta + p.β * (-p.B / (1 + p.β) ^ 2)) * (stateCV x + stateCDV x / p.kappa) -
        (p.α * p.β * p.eta / p.kappa ^ 2) * stateCDV x * (-p.δ / (1 + p.β) ^ 2) +
        p.α * p.β * (-p.B / (1 + p.β) ^ 2) * (stateCDV x / p.kappa) -
        (p.α * (p.β * p.eta) / p.kappa ^ 2) * stateCDV x * (-p.δ / (1 + p.β) ^ 2) := rfl

/-- Counterexample showing that for every admissible parameter vector `p` (which satisfies
$\beta \le 1 < \delta$) and every state with $C_{DV} > 0$, the literal formula printed on
line 851 of Section 4.4 differs strictly from the true partial derivative
$\partial_\beta \dot{D}$ (`stateD (partialBetaVectorField ...)`). -/
theorem sourceBetaVarD_discrepancy_witness (p : Params) {x : State} (hcdv : 0 < stateCDV x) :
    sourcePrintedBetaVarDForcing p x ≠
      stateD (partialBetaVectorField p.B p.δ p.α x p.β) := by
  unfold sourcePrintedBetaVarDForcing partialBetaVectorField
  simp only [stateD_mkState, etaOfBeta_params, kappaOfBeta_params]
  set dη : ℝ := -p.B / (1 + p.β) ^ 2
  set dκ : ℝ := -p.δ / (1 + p.β) ^ 2
  have h1 : 0 < 1 + p.β := p.one_add_β_pos
  have h1_ne : (1 + p.β) ≠ 0 := ne_of_gt h1
  have hκ_pos : 0 < p.kappa := p.kappa_pos
  have hκ_ne : p.kappa ≠ 0 := ne_of_gt hκ_pos
  have hsub_part : dη / p.kappa - p.eta * dκ / p.kappa ^ 2 =
      -p.B / ((1 + p.β) ^ 2 * p.kappa ^ 2) := by
    simp only [dη, dκ, Params.eta_def, Params.kappa_def]
    have hκ' : 1 + p.δ / (1 + p.β) ≠ 0 := by rwa [← Params.kappa_def]
    field_simp [h1_ne, hκ']
    ring
  have hdiff :
      (p.α * (p.eta + p.β * dη) * (stateCV x + stateCDV x / p.kappa) -
        p.α * p.β * p.eta / p.kappa ^ 2 * stateCDV x * dκ +
        p.α * p.β * dη * (stateCDV x / p.kappa) -
        p.α * (p.β * p.eta) / p.kappa ^ 2 * stateCDV x * dκ) -
      (p.α * (p.eta + p.β * dη) * (stateCV x + stateCDV x / p.kappa) -
        p.α * p.β * p.eta / p.kappa ^ 2 * stateCDV x * dκ +
        p.α * p.δ * dη * (stateCDV x / p.kappa) -
        p.α * p.δ * p.eta / p.kappa ^ 2 * stateCDV x * dκ) =
      p.α * (p.δ - p.β) * p.B * stateCDV x / ((1 + p.β) ^ 2 * p.kappa ^ 2) := by
    linear_combination p.α * (p.β - p.δ) * stateCDV x * hsub_part
  intro heq
  have hzero : p.α * (p.δ - p.β) * p.B * stateCDV x / ((1 + p.β) ^ 2 * p.kappa ^ 2) = 0 := by
    linarith
  have hδβ : 0 < p.δ - p.β := by linarith [p.β_le_one, p.one_lt_δ]
  have hpos : 0 < p.α * (p.δ - p.β) * p.B * stateCDV x / ((1 + p.β) ^ 2 * p.kappa ^ 2) := by
    have := p.α_pos; have := p.B_pos; positivity
  linarith

/-- Counterexample showing that the literal $\partial C_{DV}/\partial \beta$ Jacobian coefficient
printed on line 852 of Section 4.4, $(\alpha \beta \eta + \alpha \eta_D) / \kappa$ with
$\eta_D = \beta \eta$, strictly differs from the exact Jacobian entry
`jacobianMatrix p x 5 3 = α (β + δ) η / κ` for every admissible parameter vector `p`. -/
theorem sourceBetaVarD_jacobian_discrepancy_witness (p : Params) (x : State) :
    (p.α * p.β * p.eta + p.α * (p.β * p.eta)) / p.kappa ≠ jacobianMatrix p x 5 3 := by
  rw [jacobianMatrix_apply]
  change (p.α * p.β * p.eta + p.α * (p.β * p.eta)) / p.kappa ≠
    p.α * (p.β + p.δ) * p.eta / p.kappa
  intro heq
  have hκ_ne : p.kappa ≠ 0 := ne_of_gt p.kappa_pos
  have hmul : p.α * p.β * p.eta + p.α * (p.β * p.eta) = p.α * (p.β + p.δ) * p.eta :=
    (div_left_inj₀ hκ_ne).mp heq
  have hzero : p.α * (p.δ - p.β) * p.eta = 0 := by linarith
  have hδβ : 0 < p.δ - p.β := by linarith [p.β_le_one, p.one_lt_δ]
  have hpos : 0 < p.α * (p.δ - p.β) * p.eta := by
    have := p.α_pos; have := p.eta_pos; positivity
  linarith

/-- Auxiliary helper: any coordinate-wise `vectorFieldOfBeta` family along a curve `b ↦ sol t b`
with derivative `w t` at `p.β` differentiates to `betaVariationalRHS p (sol t p.β) (w t)`. -/
private lemma hasDerivAt_vectorFieldOfBeta_comp (p : Params) (sol : ℝ → ℝ → State)
    (t : ℝ) {wt : State} (hwt : HasDerivAt (fun b => sol t b) wt p.β) :
    HasDerivAt (fun b => vectorFieldOfBeta p.B p.δ p.ι p.α (sol t b) b)
      (betaVariationalRHS p (sol t p.β) wt) p.β := by
  have hcomp_coord : ∀ i : Fin 6,
      HasDerivAt (fun b => vectorFieldOfBeta p.B p.δ p.ι p.α (sol t b) b i)
        (betaVariationalRHS p (sol t p.β) wt i) p.β := by
    have hcoord : ∀ j : Fin 6, HasDerivAt (fun b => sol t b j) (wt j) p.β := fun j =>
      ((ContinuousLinearMap.proj j).comp
        (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
        p.β hwt
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    have h3 := hcoord 3
    have h4 := hcoord 4
    have h5 := hcoord 5
    have hβ : 1 + p.β ≠ 0 := ne_of_gt p.one_add_β_pos
    have hκ : kappaOfBeta p.δ p.β ≠ 0 := ne_of_gt p.kappa_pos
    have hdη := hasDerivAt_etaOfBeta p.B hβ
    have hdκ := hasDerivAt_kappaOfBeta p.δ hβ
    have hcoords := betaVariationalRHS_coords p (sol t p.β) wt
    intro i
    fin_cases i
    · have hd := (h0.const_mul (-p.ι)).mul (h4.add h5)
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun b => rfl) |>.congr_deriv ?_
      change -p.ι * wt 0 * (sol t p.β 4 + sol t p.β 5) +
          -p.ι * sol t p.β 0 * (wt 4 + wt 5) =
        stateC (betaVariationalRHS p (sol t p.β) wt)
      rw [hcoords.1]
      simp only [stateC_eq, stateV_eq, stateD_eq]
      ring
    · have hd := ((h0.const_mul p.ι).mul h4).sub (h1.mul ((h5.const_mul p.ι).add_const p.α))
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun b => rfl) |>.congr_deriv ?_
      change p.ι * wt 0 * sol t p.β 4 + p.ι * sol t p.β 0 * wt 4 -
          (wt 1 * (p.ι * sol t p.β 5 + p.α) + sol t p.β 1 * (p.ι * wt 5)) =
        stateCV (betaVariationalRHS p (sol t p.β) wt)
      rw [hcoords.2.1]
      simp only [stateC_eq, stateCV_eq, stateV_eq, stateD_eq]
      ring
    · have hd := ((h0.mul h5).sub (h2.mul h4)).const_mul p.ι
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun b => rfl) |>.congr_deriv ?_
      change p.ι * (wt 0 * sol t p.β 5 + sol t p.β 0 * wt 5 -
          (wt 2 * sol t p.β 4 + sol t p.β 2 * wt 4)) =
        stateCD (betaVariationalRHS p (sol t p.β) wt)
      rw [hcoords.2.2.1]
      simp only [stateC_eq, stateCD_eq, stateV_eq, stateD_eq]
      ring
    · have hd := (((h2.mul h4).add (h1.mul h5)).const_mul p.ι).sub (h3.const_mul p.α)
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun b => rfl) |>.congr_deriv ?_
      change p.ι * (wt 2 * sol t p.β 4 + sol t p.β 2 * wt 4 +
          (wt 1 * sol t p.β 5 + sol t p.β 1 * wt 5)) - p.α * wt 3 =
        stateCDV (betaVariationalRHS p (sol t p.β) wt)
      rw [hcoords.2.2.2.1]
      simp only [stateCV_eq, stateCD_eq, stateCDV_eq, stateV_eq, stateD_eq]
      ring
    · have hdiv := h3.div hdκ hκ
      have hd := ((hdη.const_mul p.α).mul (h1.add hdiv)).sub
        ((h4.const_mul p.ι).mul (h0.add h2))
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun b => rfl) |>.congr_deriv ?_
      change p.α * (-p.B / (1 + p.β) ^ 2) * (sol t p.β 1 + sol t p.β 3 / kappaOfBeta p.δ p.β) +
          p.α * etaOfBeta p.B p.β * (wt 1 + (wt 3 * kappaOfBeta p.δ p.β -
            sol t p.β 3 * (-p.δ / (1 + p.β) ^ 2)) / kappaOfBeta p.δ p.β ^ 2) -
          (p.ι * wt 4 * (sol t p.β 0 + sol t p.β 2) +
            p.ι * sol t p.β 4 * (wt 0 + wt 2)) =
        stateV (betaVariationalRHS p (sol t p.β) wt)
      rw [hcoords.2.2.2.2.1]
      simp only [etaOfBeta_params, kappaOfBeta_params, stateC_eq, stateCV_eq, stateCD_eq,
        stateCDV_eq, stateV_eq]
      have hκ' : p.kappa ≠ 0 := ne_of_gt p.kappa_pos
      field_simp [hκ']
      ring
    · have hdiv := h3.div hdκ hκ
      have hβη := (hasDerivAt_id p.β).mul hdη
      have ht1 := (hβη.const_mul p.α).mul (h1.add hdiv)
      have ht2 := (hdη.const_mul (p.α * p.δ)).mul hdiv
      have ht3 := (h5.const_mul p.ι).mul (h0.add h1)
      have hd := (ht1.add ht2).sub ht3
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun b => ?_) |>.congr_deriv ?_
      · change p.α * b * etaOfBeta p.B b * (sol t b 1 + sol t b 3 / kappaOfBeta p.δ b) +
            p.α * p.δ * etaOfBeta p.B b * (sol t b 3 / kappaOfBeta p.δ b) -
            p.ι * sol t b 5 * (sol t b 0 + sol t b 1) =
          p.α * (b * etaOfBeta p.B b) * (sol t b 1 + sol t b 3 / kappaOfBeta p.δ b) +
            p.α * p.δ * etaOfBeta p.B b * (sol t b 3 / kappaOfBeta p.δ b) -
            p.ι * sol t b 5 * (sol t b 0 + sol t b 1)
        ring
      · simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.div_apply]
        change (p.α * (1 * etaOfBeta p.B p.β + p.β * (-p.B / (1 + p.β) ^ 2)) *
              (sol t p.β 1 + sol t p.β 3 / kappaOfBeta p.δ p.β) +
            p.α * (p.β * etaOfBeta p.B p.β) *
              (wt 1 + (wt 3 * kappaOfBeta p.δ p.β -
                sol t p.β 3 * (-p.δ / (1 + p.β) ^ 2)) / kappaOfBeta p.δ p.β ^ 2)) +
            (p.α * p.δ * (-p.B / (1 + p.β) ^ 2) * (sol t p.β 3 / kappaOfBeta p.δ p.β) +
              p.α * p.δ * etaOfBeta p.B p.β *
                ((wt 3 * kappaOfBeta p.δ p.β -
                  sol t p.β 3 * (-p.δ / (1 + p.β) ^ 2)) / kappaOfBeta p.δ p.β ^ 2)) -
            (p.ι * wt 5 * (sol t p.β 0 + sol t p.β 1) +
              p.ι * sol t p.β 5 * (wt 0 + wt 1)) =
          stateD (betaVariationalRHS p (sol t p.β) wt)
        rw [hcoords.2.2.2.2.2]
        simp only [etaOfBeta_params, kappaOfBeta_params, stateC_eq, stateCV_eq, stateCDV_eq,
          stateD_eq]
        have hκ' : p.kappa ≠ 0 := ne_of_gt p.kappa_pos
        field_simp [hκ']
        ring
  have hcomp_pi : HasDerivAt (fun b => (EuclideanSpace.equiv (Fin 6) ℝ)
      (vectorFieldOfBeta p.B p.δ p.ι p.α (sol t b) b))
      ((EuclideanSpace.equiv (Fin 6) ℝ) (betaVariationalRHS p (sol t p.β) wt)) p.β :=
    hasDerivAt_pi.mpr hcomp_coord
  have hcomp :=
    (EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      p.β hcomp_pi
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun b => ?_) |>.congr_deriv ?_
  · simp
  · simp

/-- Pointwise derivation of the $\beta$-variational ODE (Section 4.4, lines 828–853) from
$C^2$ regularity of a parameter-dependent ODE solution family `sol`: mixed partial derivatives
commute automatically by Schwarz's theorem (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem hasDerivAt_betaVariational_at (p : Params) (sol : ℝ → ℝ → State) {t : ℝ}
    (hsmooth : ContDiffAt ℝ 2 (Function.uncurry sol) (t, p.β))
    (hode : ∀ᶠ b in 𝓝 p.β,
      HasDerivAt (fun τ => sol τ b) (vectorFieldOfBeta p.B p.δ p.ι p.α (sol t b) b) t) :
    HasDerivAt (fun τ => deriv (fun b => sol τ b) p.β)
      (betaVariationalRHS p (sol t p.β) (deriv (fun b => sol t b) p.β)) t := by
  let g : ℝ × ℝ → State := Function.uncurry sol
  let D2 := fderiv ℝ (fderiv ℝ g) (t, p.β)
  have hD2 : HasFDerivAt (fderiv ℝ g) D2 (t, p.β) :=
    ((hsmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : D2 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
      D2 ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
    hsmooth.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have hev_cd : ∀ᶠ q in 𝓝 (t, p.β), ContDiffAt ℝ 2 g q := hsmooth.eventually (by norm_num)
  have hev_diff_τ : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ g (τ, p.β) := by
    have hslice : ContinuousAt (fun τ : ℝ => (τ, p.β)) t :=
      continuousAt_id.prodMk continuousAt_const
    exact (hslice.eventually hev_cd).mono fun τ hτ => hτ.differentiableAt (by norm_num)
  have hev_diff_b : ∀ᶠ b in 𝓝 p.β, DifferentiableAt ℝ g (t, b) := by
    have hslice : ContinuousAt (fun b : ℝ => (t, b)) p.β :=
      continuousAt_const.prodMk continuousAt_id
    exact (hslice.eventually hev_cd).mono fun b hb => hb.differentiableAt (by norm_num)
  have hw_eq : ∀ᶠ τ in 𝓝 t, deriv (fun b => sol τ b) p.β = fderiv ℝ g (τ, p.β) (0, 1) := by
    refine hev_diff_τ.mono fun τ hτ => ?_
    have hslice : HasDerivAt (fun b : ℝ => (τ, b)) ((0 : ℝ), (1 : ℝ)) p.β :=
      (hasDerivAt_const p.β τ).prodMk (hasDerivAt_id p.β)
    exact (hτ.hasFDerivAt.comp_hasDerivAt p.β hslice).deriv
  have hd_left : HasDerivAt (fun τ => fderiv ℝ g (τ, p.β) (0, 1)) (D2 (1, 0) (0, 1)) t := by
    have h1 : HasFDerivAt (fun q => fderiv ℝ g q ((0 : ℝ), (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ State ((0 : ℝ), (1 : ℝ))).comp D2) (t, p.β) :=
      (ContinuousLinearMap.apply ℝ State ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (t, p.β) hD2
    have h2 : HasDerivAt (fun τ : ℝ => (τ, p.β)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t p.β)
    exact h1.comp_hasDerivAt t h2
  have hwt : HasDerivAt (fun b => sol t b) (deriv (fun b => sol t b) p.β) p.β := by
    have hg0 : DifferentiableAt ℝ g (t, p.β) := hsmooth.differentiableAt (by norm_num)
    have hslice : HasDerivAt (fun b : ℝ => (t, b)) ((0 : ℝ), (1 : ℝ)) p.β :=
      (hasDerivAt_const p.β t).prodMk (hasDerivAt_id p.β)
    have hderiv : HasDerivAt (fun b => sol t b) (fderiv ℝ g (t, p.β) (0, 1)) p.β :=
      hg0.hasFDerivAt.comp_hasDerivAt p.β hslice
    simpa only [← hderiv.deriv] using hderiv
  have hd_field := hasDerivAt_vectorFieldOfBeta_comp p sol t hwt
  have hd_right : HasDerivAt (fun b => fderiv ℝ g (t, b) (1, 0)) (D2 (0, 1) (1, 0)) p.β := by
    have h1 : HasFDerivAt (fun q => fderiv ℝ g q ((1 : ℝ), (0 : ℝ)))
        ((ContinuousLinearMap.apply ℝ State ((1 : ℝ), (0 : ℝ))).comp D2) (t, p.β) :=
      (ContinuousLinearMap.apply ℝ State ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, p.β) hD2
    have h2 : HasDerivAt (fun b : ℝ => (t, b)) ((0 : ℝ), (1 : ℝ)) p.β :=
      (hasDerivAt_const p.β t).prodMk (hasDerivAt_id p.β)
    exact h1.comp_hasDerivAt p.β h2
  have heq_b : (fun b => fderiv ℝ g (t, b) (1, 0)) =ᶠ[𝓝 p.β]
      fun b => vectorFieldOfBeta p.B p.δ p.ι p.α (sol t b) b := by
    filter_upwards [hev_diff_b, hode] with b hb_diff hb_ode
    have hslice : HasDerivAt (fun τ : ℝ => (τ, b)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t b)
    have hder := (hb_diff.hasFDerivAt.comp_hasDerivAt t hslice).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
    exact hder.unique hb_ode
  have hval_eq : D2 (0, 1) (1, 0) =
      betaVariationalRHS p (sol t p.β) (deriv (fun b => sol t b) p.β) :=
    (hd_right.congr_of_eventuallyEq heq_b.symm).unique hd_field
  refine (hd_left.congr_of_eventuallyEq hw_eq).congr_deriv ?_
  rw [hsymm, hval_eq]

/-- Global derivation of the $\beta$-variational ODE (Section 4.4, lines 828–862):
for any $C^2$ family of solutions $x(t; \beta)$ with fixed initial condition $x(0; \beta) = x_0$
solving $\dot{x}(t; \beta) = F(x(t; \beta); \beta)$ near $\beta_0$, the parameter derivative
$w(t) = \partial_\beta x(t; \beta_0)$ satisfies the initial-value problem
$\dot{w}(t) = \partial_\beta F(x(t; \beta_0); \beta_0) + DF(x(t; \beta_0); \beta_0) \cdot w(t)$
with $w(0) = 0$. -/
theorem hasDerivAt_betaVariational_of_family (p : Params)
    (sol : ℝ → ℝ → State) (x₀ : State)
    (hinit : ∀ β, sol 0 β = x₀)
    (hsmooth : ∀ t, ContDiffAt ℝ 2 (Function.uncurry sol) (t, p.β))
    (hode : ∀ t, ∀ᶠ b in 𝓝 p.β,
      HasDerivAt (fun τ => sol τ b) (vectorFieldOfBeta p.B p.δ p.ι p.α (sol t b) b) t) :
    let w : ℝ → State := fun t => deriv (fun b => sol t b) p.β
    w 0 = 0 ∧ ∀ t, HasDerivAt w (betaVariationalRHS p (sol t p.β) (w t)) t := by
  refine ⟨?_, fun t => hasDerivAt_betaVariational_at p sol (hsmooth t) (hode t)⟩
  have h0 : (fun b => sol 0 b) = fun _ => x₀ := funext hinit
  simp [h0]

/-- Local existence of a $C^2$ parameter-dependent solution family of the betacoronavirus ODE
through any state $x_0$ and admissible parameters `p`, satisfying the non-homogeneous
$\beta$-variational ODE (`w 0 = 0`, $\dot{w} = \partial_\beta F + DF \cdot w$) in a neighborhood
of $t = 0$. -/
theorem exists_betaVariational_local_solution (p : Params) (x₀ : State) :
    ∃ sol : ℝ → ℝ → State,
      (∀ β, sol 0 β = x₀) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Function.uncurry sol) (t, p.β)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ b in 𝓝 p.β,
        HasDerivAt (fun τ => sol τ b) (vectorFieldOfBeta p.B p.δ p.ι p.α (sol t b) b) t) ∧
      (deriv (fun b => sol 0 b) p.β = 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun τ => deriv (fun b => sol τ b) p.β)
          (betaVariationalRHS p (sol t p.β) (deriv (fun b => sol t b) p.β)) t) := by
  let augField : ℝ × State → ℝ × State := fun q =>
    (0, vectorFieldOfBeta p.B p.δ p.ι p.α q.2 q.1)
  let dom : Set (ℝ × State) := {q | 0 < 1 + q.1}
  have hdom_open : IsOpen dom :=
    isOpen_lt continuous_const (continuous_const.add continuous_fst)
  have hdom_mem : (p.β, x₀) ∈ dom := p.one_add_β_pos
  have hbeta_cd : ContDiffOn ℝ 2 (fun q : ℝ × State => (1 : ℝ) + q.1) dom :=
    contDiffOn_const.add contDiff_fst.contDiffOn
  have hbeta_ne : ∀ q ∈ dom, (1 : ℝ) + q.1 ≠ 0 := fun _ hq => ne_of_gt hq
  have heta_cd : ContDiffOn ℝ 2 (fun q : ℝ × State => etaOfBeta p.B q.1) dom :=
    contDiffOn_const.div hbeta_cd hbeta_ne
  have hkappa_cd : ContDiffOn ℝ 2 (fun q : ℝ × State => kappaOfBeta p.δ q.1) dom :=
    contDiffOn_const.add (contDiffOn_const.div hbeta_cd hbeta_ne)
  have hkappa_ne : ∀ q ∈ dom, kappaOfBeta p.δ q.1 ≠ 0 := fun _ hq => by
    rw [kappaOfBeta_def]
    exact ne_of_gt (by linarith [div_pos p.δ_pos hq])
  have hcoord : ∀ j : Fin 6, ContDiffOn ℝ 2 (fun q : ℝ × State => q.2 j) dom := fun j =>
    (((ContinuousLinearMap.proj j).comp
      (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap).contDiff.comp
      contDiff_snd).contDiffOn
  have hpi_cd : ContDiffOn ℝ 2
      (fun q : ℝ × State =>
        (EuclideanSpace.equiv (Fin 6) ℝ) (vectorFieldOfBeta p.B p.δ p.ι p.α q.2 q.1)) dom := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact ((contDiffOn_const.mul (hcoord 0)).mul ((hcoord 4).add (hcoord 5)))
    · exact (((contDiffOn_const.mul (hcoord 0)).mul (hcoord 4)).sub
        ((hcoord 1).mul ((contDiffOn_const.mul (hcoord 5)).add contDiffOn_const)))
    · exact (contDiffOn_const.mul
        (((hcoord 0).mul (hcoord 5)).sub ((hcoord 2).mul (hcoord 4))))
    · exact ((contDiffOn_const.mul
        (((hcoord 2).mul (hcoord 4)).add ((hcoord 1).mul (hcoord 5)))).sub
        (contDiffOn_const.mul (hcoord 3)))
    · exact (((contDiffOn_const.mul heta_cd).mul
        ((hcoord 1).add ((hcoord 3).div hkappa_cd hkappa_ne))).sub
        ((contDiffOn_const.mul (hcoord 4)).mul ((hcoord 0).add (hcoord 2))))
    · exact ((((contDiffOn_const.mul contDiff_fst.contDiffOn).mul heta_cd).mul
        ((hcoord 1).add ((hcoord 3).div hkappa_cd hkappa_ne))).add
        ((contDiffOn_const.mul heta_cd).mul ((hcoord 3).div hkappa_cd hkappa_ne))).sub
        ((contDiffOn_const.mul (hcoord 5)).mul ((hcoord 0).add (hcoord 1)))
  have haug_cd : ContDiffOn ℝ 2 augField dom :=
    contDiffOn_const.prodMk
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
        hpi_cd)
  obtain ⟨Φ, hΦ_cd, hΦ_zero, _, hΦ_ode⟩ :=
    ODE.exists_contDiffAt_localFlow (n := (1 : ℕ∞)) augField
      (by exact_mod_cast haug_cd) (hdom_open.mem_nhds hdom_mem)
  let sol : ℝ → ℝ → State := fun t b => (Φ (b, x₀) t).2
  have hsol_init : ∀ b, sol 0 b = x₀ := fun b => by simp [sol, hΦ_zero]
  have hsol_cd0 : ContDiffAt ℝ 2 (Function.uncurry sol) (0, p.β) := by
    have hmap : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ((q.2, x₀), q.1)) (0, p.β) :=
      ((contDiffAt_snd.prodMk contDiffAt_const).prodMk contDiffAt_fst)
    have hΦ_snd : ContDiffAt ℝ 2 (fun r : (ℝ × State) × ℝ => (Φ r.1 r.2).2) ((p.β, x₀), 0) :=
      contDiffAt_snd.comp ((p.β, x₀), 0) hΦ_cd
    exact hΦ_snd.comp (0, p.β) hmap
  have hsol_cd : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Function.uncurry sol) (t, p.β) := by
    have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), p.β), ContDiffAt ℝ 2 (Function.uncurry sol) q :=
      hsol_cd0.eventually (by norm_num)
    exact (continuousAt_id.prodMk continuousAt_const).eventually h1
  rw [nhds_prod_eq] at hΦ_ode
  obtain ⟨W, hW, T₀, hT₀, hWT⟩ := mem_prod_iff.mp hΦ_ode
  obtain ⟨δt, hδt_pos, hδt_sub⟩ := Metric.mem_nhds_iff.mp hT₀
  have hW_b : {b : ℝ | (b, x₀) ∈ W} ∈ 𝓝 p.β :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hW
  have hsol_ode : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ b in 𝓝 p.β,
      HasDerivAt (fun τ => sol τ b) (vectorFieldOfBeta p.B p.δ p.ι p.α (sol t b) b) t := by
    refine eventually_of_mem (Metric.ball_mem_nhds 0 hδt_pos) fun t ht => ?_
    refine eventually_of_mem hW_b fun b hb => ?_
    have hfst_deriv : ∀ τ ∈ Metric.ball (0 : ℝ) δt,
        HasDerivAt (fun s => (Φ (b, x₀) s).1) 0 τ := fun τ hτ =>
      (ContinuousLinearMap.fst ℝ ℝ State).hasFDerivAt.comp_hasDerivAt τ
        (hWT (mk_mem_prod hb (hδt_sub hτ)))
    have hfst_eq : (Φ (b, x₀) t).1 = b := by
      have hconst := IsOpen.is_const_of_fderiv_eq_zero Metric.isOpen_ball
        (convex_ball (0 : ℝ) δt).isPreconnected
        (fun τ hτ => (hfst_deriv τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by simp [(hfst_deriv τ hτ).hasFDerivAt.fderiv])
        ht (Metric.mem_ball_self hδt_pos)
      simpa [hΦ_zero] using hconst
    have hsnd : HasDerivAt (fun τ => sol τ b) (augField (Φ (b, x₀) t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ State).hasFDerivAt.comp_hasDerivAt t
        (hWT (mk_mem_prod hb (hδt_sub ht)))
    exact hsnd.congr_deriv (by dsimp only [augField, sol]; rw [hfst_eq])
  have hw0 : deriv (fun b => sol 0 b) p.β = 0 := by
    have h0 : (fun b => sol 0 b) = fun _ => x₀ := funext hsol_init
    simp [h0]
  refine ⟨sol, hsol_init, hsol_cd, hsol_ode, hw0, ?_⟩
  filter_upwards [hsol_cd, hsol_ode] with t ht_cd ht_ode
  exact hasDerivAt_betaVariational_at p sol ht_cd ht_ode

/-! ### First-order variational equation with respect to initial conditions (Appendix B) -/

/-- Appendix B, Eqs. `\label{VE}` and `\label{VE:ic}` for any globally Lipschitz $C^1$ autonomous
vector field $f \colon E \to E$ on a real Banach space $E$: the spatial Fréchet derivative
$\Phi(t) = D\varphi_t(x_0)$ of the flow $\varphi_t$ satisfies the homogeneous linear variational
ODE $\frac{d}{dt} \Phi(t) = Df(\varphi_t(x_0)) \circ \Phi(t)$ with initial condition
$\Phi(0) = \mathrm{Id}_E$. -/
theorem hasDerivAt_icVariational_of_flowOfLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : NNReal} (hf : LipschitzWith K f) (hfs : ContDiff ℝ 1 f) (x₀ : E) :
    fderiv ℝ (TauCeti.flowOfLipschitz f hf 0) x₀ = ContinuousLinearMap.id ℝ E ∧
    ∀ t : ℝ, HasDerivAt (fun τ => fderiv ℝ (TauCeti.flowOfLipschitz f hf τ) x₀)
      ((fderiv ℝ f (TauCeti.flowOfLipschitz f hf t x₀)).comp
        (fderiv ℝ (TauCeti.flowOfLipschitz f hf t) x₀)) t := by
  refine ⟨?_, fun t => TauCeti.hasDerivAt_fderiv_flowOfLipschitz hf hfs x₀ t⟩
  have h0 : TauCeti.flowOfLipschitz f hf 0 = id := by
    ext x
    exact Flow.map_zero_apply _ x
  rw [h0, fderiv_id]

/-- Pointwise derivation of Appendix B Eq. `\label{VE}` via Schwarz symmetry for any $C^2$
solution family `sol` of $\dot{x} = f(x)$. -/
theorem hasDerivAt_icVariational_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {sol : ℝ → E → E} {x₀ : E} {t : ℝ}
    (hsmooth : ContDiffAt ℝ 2 (Function.uncurry sol) (t, x₀))
    (hf : DifferentiableAt ℝ f (sol t x₀))
    (hode : ∀ᶠ y in 𝓝 x₀, HasDerivAt (fun τ => sol τ y) (f (sol t y)) t) :
    HasDerivAt (fun τ => fderiv ℝ (sol τ) x₀)
      ((fderiv ℝ f (sol t x₀)).comp (fderiv ℝ (sol t) x₀)) t := by
  let g : ℝ × E → E := Function.uncurry sol
  let D2 := fderiv ℝ (fderiv ℝ g) (t, x₀)
  have hD2 : HasFDerivAt (fderiv ℝ g) D2 (t, x₀) :=
    ((hsmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : ∀ v : E, D2 ((1 : ℝ), (0 : E)) ((0 : ℝ), v) =
      D2 ((0 : ℝ), v) ((1 : ℝ), (0 : E)) := fun v =>
    hsmooth.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : E)) ((0 : ℝ), v)
  have hev_cd : ∀ᶠ q in 𝓝 (t, x₀), ContDiffAt ℝ 2 g q := hsmooth.eventually (by norm_num)
  have hev_diff_τ : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ g (τ, x₀) := by
    have hslice : ContinuousAt (fun τ : ℝ => (τ, x₀)) t :=
      continuousAt_id.prodMk continuousAt_const
    exact (hslice.eventually hev_cd).mono fun τ hτ => hτ.differentiableAt (by norm_num)
  have hev_diff_y : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g (t, y) := by
    have hslice : ContinuousAt (fun y : E => (t, y)) x₀ :=
      continuousAt_const.prodMk continuousAt_id
    exact (hslice.eventually hev_cd).mono fun y hy => hy.differentiableAt (by norm_num)
  have hΦ_eq : ∀ᶠ τ in 𝓝 t,
      fderiv ℝ (sol τ) x₀ = (fderiv ℝ g (τ, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    refine hev_diff_τ.mono fun τ hτ => ?_
    exact (hτ.hasFDerivAt.comp x₀
      ((hasFDerivAt_const τ x₀).prodMk (hasFDerivAt_id x₀))).fderiv
  let compInr : (ℝ × E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hd_left : HasDerivAt (fun τ => (fderiv ℝ g (τ, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (compInr (D2 ((1 : ℝ), (0 : E)))) t := by
    have h1 : HasFDerivAt (fun q => compInr (fderiv ℝ g q)) (compInr.comp D2) (t, x₀) :=
      compInr.hasFDerivAt.comp (t, x₀) hD2
    have h2 : HasDerivAt (fun τ : ℝ => (τ, x₀)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x₀)
    exact h1.comp_hasDerivAt t h2
  have hΦt : HasFDerivAt (sol t) (fderiv ℝ (sol t) x₀) x₀ := by
    have hg0 : DifferentiableAt ℝ g (t, x₀) := hsmooth.differentiableAt (by norm_num)
    exact (hg0.hasFDerivAt.comp x₀
      ((hasFDerivAt_const t x₀).prodMk (hasFDerivAt_id x₀))).differentiableAt.hasFDerivAt
  have hcomp_f : HasFDerivAt (fun y => f (sol t y))
      ((fderiv ℝ f (sol t x₀)).comp (fderiv ℝ (sol t) x₀)) x₀ :=
    hf.hasFDerivAt.comp x₀ hΦt
  have hd_right : HasFDerivAt (fun y => fderiv ℝ g (t, y) ((1 : ℝ), (0 : E)))
      (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp D2).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) x₀ := by
    have h1 : HasFDerivAt (fun q => fderiv ℝ g q ((1 : ℝ), (0 : E)))
        ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp D2) (t, x₀) :=
      (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp (t, x₀) hD2
    have h2 : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x₀ :=
      (hasFDerivAt_const t x₀).prodMk (hasFDerivAt_id x₀)
    exact h1.comp x₀ h2
  have heq_y : (fun y => fderiv ℝ g (t, y) ((1 : ℝ), (0 : E))) =ᶠ[𝓝 x₀]
      fun y => f (sol t y) := by
    filter_upwards [hev_diff_y, hode] with y hy_diff hy_ode
    have hslice : HasDerivAt (fun τ : ℝ => (τ, y)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hder := (hy_diff.hasFDerivAt.comp_hasDerivAt t hslice).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
    exact hder.unique hy_ode
  have hfderiv_eq :
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp D2).comp
        (ContinuousLinearMap.inr ℝ ℝ E) =
      (fderiv ℝ f (sol t x₀)).comp (fderiv ℝ (sol t) x₀) :=
    (hd_right.congr_of_eventuallyEq heq_y.symm).unique hcomp_f
  have hderiv_eq : compInr (D2 ((1 : ℝ), (0 : E))) =
      (fderiv ℝ f (sol t x₀)).comp (fderiv ℝ (sol t) x₀) := by
    rw [← hfderiv_eq]
    ext v
    exact hsymm v
  refine (hd_left.congr_of_eventuallyEq hΦ_eq).congr_deriv ?_
  exact hderiv_eq

/-- Appendix B, Eqs. `\label{VE}` and `\label{VE:ic}` for any $C^2$ solution family
$x(t; x_0)$ of $\dot{x} = f(x)$ on a normed space $E$, proved via Schwarz symmetry of second
derivatives without assuming commutativity separately. -/
theorem hasDerivAt_icVariational_of_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {sol : ℝ → E → E} {x₀ : E}
    (hinit : ∀ y, sol 0 y = y)
    (hsmooth : ∀ t, ContDiffAt ℝ 2 (Function.uncurry sol) (t, x₀))
    (hf : ∀ t, DifferentiableAt ℝ f (sol t x₀))
    (hode : ∀ t, ∀ᶠ y in 𝓝 x₀, HasDerivAt (fun τ => sol τ y) (f (sol t y)) t) :
    fderiv ℝ (sol 0) x₀ = ContinuousLinearMap.id ℝ E ∧
    ∀ t, HasDerivAt (fun τ => fderiv ℝ (sol τ) x₀)
      ((fderiv ℝ f (sol t x₀)).comp (fderiv ℝ (sol t) x₀)) t := by
  refine ⟨?_, fun t => hasDerivAt_icVariational_at (hsmooth t) (hf t) (hode t)⟩
  have : sol 0 = id := funext hinit
  rw [this, fderiv_id]

/-- Direct instantiation of Appendix B Eqs. `\label{VE}` and `\label{VE:ic}` on the
betacoronavirus vector field `vectorField p` near any state $x_0 \in \mathbb{R}^6$, via
`ODE.exists_contDiffAt_localFlow`. -/
theorem exists_icVariational_local_solution (p : Params) (x₀ : State) :
    ∃ sol : ℝ → State → State,
      (∀ y, sol 0 y = y) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Function.uncurry sol) (t, x₀)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x₀,
        HasDerivAt (fun τ => sol τ y) (vectorField p (sol t y)) t) ∧
      (fderiv ℝ (sol 0) x₀ = ContinuousLinearMap.id ℝ State ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun τ => fderiv ℝ (sol τ) x₀)
          ((jacobianCLM p (sol t x₀)).comp (fderiv ℝ (sol t) x₀)) t) := by
  have hcontDiff : ContDiff ℝ 2 (vectorField p) := by
    have hcoord : ∀ j : Fin 6, ContDiff ℝ 2 (fun x : State => x j) := fun j =>
      ((ContinuousLinearMap.proj j).comp
        (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap).contDiff
    have hpi : ContDiff ℝ 2
        (fun x : State => (EuclideanSpace.equiv (Fin 6) ℝ) (vectorField p x)) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact ((contDiff_const.mul (hcoord 0)).mul ((hcoord 4).add (hcoord 5)))
      · exact (((contDiff_const.mul (hcoord 0)).mul (hcoord 4)).sub
          ((hcoord 1).mul ((contDiff_const.mul (hcoord 5)).add contDiff_const)))
      · exact (contDiff_const.mul (((hcoord 0).mul (hcoord 5)).sub ((hcoord 2).mul (hcoord 4))))
      · exact ((contDiff_const.mul
          (((hcoord 2).mul (hcoord 4)).add ((hcoord 1).mul (hcoord 5)))).sub
          (contDiff_const.mul (hcoord 3)))
      · exact ((contDiff_const.mul ((hcoord 1).add ((hcoord 3).div_const p.kappa))).sub
          ((contDiff_const.mul (hcoord 4)).mul ((hcoord 0).add (hcoord 2))))
      · exact (((contDiff_const.mul ((hcoord 1).add ((hcoord 3).div_const p.kappa))).add
          (contDiff_const.mul ((hcoord 3).div_const p.kappa))).sub
          ((contDiff_const.mul (hcoord 5)).mul ((hcoord 0).add (hcoord 1))))
    exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi
  obtain ⟨Φ, hΦ_cd, hΦ_zero, _, hΦ_ode⟩ :=
    ODE.exists_contDiffAt_localFlow (n := (1 : ℕ∞)) (vectorField p)
      (by exact_mod_cast hcontDiff.contDiffOn) (univ_mem : univ ∈ 𝓝 x₀)
  let sol : ℝ → State → State := fun t y => Φ y t
  have hsol_cd0 : ContDiffAt ℝ 2 (Function.uncurry sol) (0, x₀) := by
    have hswap : ContDiffAt ℝ 2 (fun q : ℝ × State => (q.2, q.1)) (0, x₀) :=
      (contDiffAt_snd.prodMk contDiffAt_fst)
    exact hΦ_cd.comp (0, x₀) hswap
  have hsol_cd : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Function.uncurry sol) (t, x₀) := by
    have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ 2 (Function.uncurry sol) q :=
      hsol_cd0.eventually (by norm_num)
    exact (continuousAt_id.prodMk continuousAt_const).eventually h1
  have hsol_ode : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x₀,
      HasDerivAt (fun τ => sol τ y) (vectorField p (sol t y)) t := by
    rw [nhds_prod_eq] at hΦ_ode
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp hΦ_ode
    exact eventually_of_mem hV fun t ht => eventually_of_mem hU fun y hy => hUV (mk_mem_prod hy ht)
  have hΦ0 : fderiv ℝ (sol 0) x₀ = ContinuousLinearMap.id ℝ State := by
    have : sol 0 = id := funext hΦ_zero
    rw [this, fderiv_id]
  refine ⟨sol, hΦ_zero, hsol_cd, hsol_ode, hΦ0, ?_⟩
  filter_upwards [hsol_cd, hsol_ode] with t ht_cd ht_ode
  have hvar := hasDerivAt_icVariational_at ht_cd (differentiable_vectorField p (sol t x₀)) ht_ode
  rwa [(hasFDerivAt_vectorField p (sol t x₀)).fderiv] at hvar

/-! ### Fitting cost function and logistic sigmoidal penalty (Section 4.5) -/

/-- Sigmoidal penalty function $\sigma(x; k, x^\ast, p) = p / (1 + e^{-k(x - x^\ast)})$
from Section 4.5 (line 915). -/
noncomputable def sigmoidPenalty (x k xStar p : ℝ) : ℝ :=
  p / (1 + Real.exp (-k * (x - xStar)))

/-- Definitional equation for `sigmoidPenalty`. -/
lemma sigmoidPenalty_def (x k xStar p : ℝ) :
    sigmoidPenalty x k xStar p = p / (1 + Real.exp (-k * (x - xStar))) := rfl

/-- Positivity of `sigmoidPenalty` whenever $p > 0$. -/
lemma sigmoidPenalty_pos (x k xStar : ℝ) {p : ℝ} (hp : 0 < p) :
    0 < sigmoidPenalty x k xStar p := by
  rw [sigmoidPenalty_def]
  exact div_pos hp (by linarith [Real.exp_pos (-k * (x - xStar))])

/-- Upper bound `sigmoidPenalty x k xStar p < p` whenever $p > 0$. -/
lemma sigmoidPenalty_lt (x k xStar : ℝ) {p : ℝ} (hp : 0 < p) :
    sigmoidPenalty x k xStar p < p := by
  rw [sigmoidPenalty_def]
  have hexp : 0 < Real.exp (-k * (x - xStar)) := Real.exp_pos _
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Strict monotonicity of `sigmoidPenalty` in $x$ whenever $k > 0$ and $p > 0$. -/
lemma sigmoidPenalty_strictMono {k p : ℝ} (hk : 0 < k) (hp : 0 < p) (xStar : ℝ) :
    StrictMono (fun x => sigmoidPenalty x k xStar p) := by
  intro x₁ x₂ hx
  change sigmoidPenalty x₁ k xStar p < sigmoidPenalty x₂ k xStar p
  rw [sigmoidPenalty_def, sigmoidPenalty_def]
  have h1 : 0 < 1 + Real.exp (-k * (x₁ - xStar)) := by linarith [Real.exp_pos (-k * (x₁ - xStar))]
  have h2 : 0 < 1 + Real.exp (-k * (x₂ - xStar)) := by linarith [Real.exp_pos (-k * (x₂ - xStar))]
  have hexp : Real.exp (-k * (x₂ - xStar)) < Real.exp (-k * (x₁ - xStar)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  exact div_lt_div_of_pos_left hp h2 (by linarith)

/-- Midpoint value: $\sigma(x^\ast; k, x^\ast, p) = p / 2$. -/
@[simp] lemma sigmoidPenalty_midpoint (k xStar p : ℝ) :
    sigmoidPenalty xStar k xStar p = p / 2 := by
  rw [sigmoidPenalty_def, sub_self, mul_zero, Real.exp_zero]
  norm_num

/-- Genetic-algorithm fitting cost function $\mathcal{F}$ of Section 4.5 (line 911):
$\mathcal{F} = \log\left(\sum_{i=1}^N (\log(V_i \widehat{V}_i^{-1}))^2 +
\sigma(\log C_T(t_{\mathrm{ref}}); k, x^\ast, p)\right)$. -/
noncomputable def fittingCost {N : ℕ} (Vobs Vsim : Fin N → ℝ) (cellSumAtRef : ℝ)
    (k xStar p : ℝ) : ℝ :=
  Real.log ((∑ i : Fin N, (Real.log (Vobs i * (Vsim i)⁻¹)) ^ 2) +
    sigmoidPenalty (Real.log cellSumAtRef) k xStar p)

/-- Definitional equation for `fittingCost`. -/
lemma fittingCost_def {N : ℕ} (Vobs Vsim : Fin N → ℝ) (cellSumAtRef k xStar p : ℝ) :
    fittingCost Vobs Vsim cellSumAtRef k xStar p =
      Real.log ((∑ i : Fin N, (Real.log (Vobs i * (Vsim i)⁻¹)) ^ 2) +
        sigmoidPenalty (Real.log cellSumAtRef) k xStar p) := rfl

/-- The argument of the outer logarithm in `fittingCost` is strictly positive whenever $p > 0$,
ensuring `fittingCost` never hits the `Real.log` totalization boundary at $0$. -/
lemma fittingCost_inner_pos {N : ℕ} (Vobs Vsim : Fin N → ℝ) (cellSumAtRef k xStar : ℝ)
    {p : ℝ} (hp : 0 < p) :
    0 < (∑ i : Fin N, (Real.log (Vobs i * (Vsim i)⁻¹)) ^ 2) +
      sigmoidPenalty (Real.log cellSumAtRef) k xStar p := by
  have hsum : 0 ≤ ∑ i : Fin N, (Real.log (Vobs i * (Vsim i)⁻¹)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [sigmoidPenalty_pos (Real.log cellSumAtRef) k xStar hp]

/-- Evaluation of the fitting cost $\mathcal{F}$ along a concrete ODE trajectory $x(t)$ at time
points $\{t_i\}_{i=1}^N$ and cell-extinction reference time $t_{\mathrm{ref}}$ (with
$t_{\mathrm{ref}} = 65$, $k = 5$, $x^\ast = -1$, $p = 10$ in Section 4.5), showing that a lower
residual cell sum $C_T(t_{\mathrm{ref}})$ strictly reduces the penalty term when
$0 < C_T(t_{\mathrm{ref}}) < C_T'(t_{\mathrm{ref}})$. -/
lemma fittingCost_of_trajectory_mono {N : ℕ} (Vobs : Fin N → ℝ)
    {tObs : Fin N → ℝ} {x x' : ℝ → State} {tRef k xStar p : ℝ}
    (hk : 0 < k) (hp : 0 < p)
    (hVeq : ∀ i : Fin N, stateV (x (tObs i)) = stateV (x' (tObs i)))
    (hCT_pos : 0 < totalCells (x tRef)) (hCT_lt : totalCells (x tRef) < totalCells (x' tRef)) :
    fittingCost Vobs (fun i => stateV (x (tObs i))) (totalCells (x tRef)) k xStar p <
      fittingCost Vobs (fun i => stateV (x' (tObs i))) (totalCells (x' tRef)) k xStar p := by
  rw [fittingCost_def, fittingCost_def]
  apply Real.log_lt_log (fittingCost_inner_pos _ _ _ _ _ hp)
  have hsum : ∑ i : Fin N, (Real.log (Vobs i * (stateV (x (tObs i)))⁻¹)) ^ 2 =
      ∑ i : Fin N, (Real.log (Vobs i * (stateV (x' (tObs i)))⁻¹)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hVeq i]
  rw [hsum]
  have hlog : Real.log (totalCells (x tRef)) < Real.log (totalCells (x' tRef)) :=
    Real.log_lt_log hCT_pos hCT_lt
  linarith [sigmoidPenalty_strictMono hk hp xStar hlog]

end Papers.arxiv_2402_08620
