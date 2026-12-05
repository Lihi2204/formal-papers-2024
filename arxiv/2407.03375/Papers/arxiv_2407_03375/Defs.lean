module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Burger, N. Loy, A. Rossi, "Asymptotic
   and stability analysis of kinetic models for opinion formation on networks: an Allen-Cahn
   approach", arXiv:2407.03375 (v1), https://arxiv.org/abs/2407.03375. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Definitions and Assumptions for Kinetic Opinion Formation on Networks

Core measure-theoretic carriers, kinetic marginals, weighted connectivity distributions,
nonlocal Allen-Cahn and linear scattering operators, and boundedness/symmetry assumptions
for Burger, Loy, and Rossi, *"Asymptotic and stability analysis of kinetic models for opinion
formation on networks: an Allen-Cahn approach"* (`arXiv:2407.03375v1`).

## Main declarations

* `Papers.arxiv_2407_03375.connDomain`, `Papers.arxiv_2407_03375.connLebMeasure`,
  `Papers.arxiv_2407_03375.IsConnectivityDensity`, `Papers.arxiv_2407_03375.connMeasure`:
  positive connectivity half-line $\mathbb{R}_+ = (0, \infty)$ and connectivity-weighted
  probability measure $\mathrm{d}\mu(c) = g(c)\,\mathrm{d}c$.
* `Papers.arxiv_2407_03375.IsKineticState`, `Papers.arxiv_2407_03375.opinionMarginalPos`,
  `Papers.arxiv_2407_03375.opinionMarginalNeg`, `Papers.arxiv_2407_03375.weightedPos`,
  `Papers.arxiv_2407_03375.weightedNeg`, `Papers.arxiv_2407_03375.localMeanOpinion`,
  `Papers.arxiv_2407_03375.totalMeanOpinion`: binary kinetic marginals and weighted fractions.
* `Papers.arxiv_2407_03375.ternaryRate`, `Papers.arxiv_2407_03375.nonlocalAllenCahnDiff`,
  `Papers.arxiv_2407_03375.allenCahnRhs`, `Papers.arxiv_2407_03375.allenCahnDiffDeriv`:
  nonlocal Allen-Cahn operator $\mathcal{D}$, interaction rate $\Gamma$, and Gateaux derivative
  $\mathcal{D}'$.
* `Papers.arxiv_2407_03375.scatteringRate`, `Papers.arxiv_2407_03375.scatteringOp`,
  `Papers.arxiv_2407_03375.scatteringAdjointOp`, `Papers.arxiv_2407_03375.scatteringRhs`:
  Ochrombel linear scattering operators $\Gamma_B$, $\mathcal{T}_B$, and $\mathcal{T}_B^*$.
* `Papers.arxiv_2407_03375.Assumption1`, `Papers.arxiv_2407_03375.Assumption2`,
  `Papers.arxiv_2407_03375.Assumption3`, `Papers.arxiv_2407_03375.Assumption4`,
  `Papers.arxiv_2407_03375.Assumption5`: kernel positivity, symmetry, and $L^\infty$ bounds.

## Source correspondence

* Compiled `main.tex` (`arXiv:2407.03375v1`):
  - `\label{eq:f}`--`\label{def:indep}`: `IsKineticState`, `opinionMarginalPos`,
    `opinionMarginalNeg`, `IsConnectivityDensity`, `meanConnectivity`.
  - `\label{def:tildepq}`--`\label{eq:Mw-ptilde}`: `weightedPos`, `weightedNeg`,
    `nonlocalAllenCahnDiff`, `ternaryRate`, `allenCahnRhs`, `localMeanOpinion`,
    `totalMeanOpinion`.
  - `\label{def.D_prime}`, `\label{def_Gl}`:
    `allenCahnDiffDeriv`, `Assumption1`, `Assumption2`, `averagedKernel`, `resolventKernel`.
  - `\label{def:GammaB}`, `\label{ass.5}`:
    `scatteringRate`, `scatteringOp`, `scatteringAdjointOp`, `scatteringRhs`, `Assumption3`,
    `Assumption4`, `Assumption5`.

## Formalization notes

See `Papers/arxiv_2407_03375/README.md` (`## Formalization Notes`) for compiled statement notes.
-/

@[expose] public section

namespace Papers.arxiv_2407_03375

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Connectivity Space and Weighted Probability Measure -/

/-- The positive connectivity domain $\mathbb{R}_+ = (0, \infty)$. -/
def connDomain : Set ℝ := Ioi 0

/-- Unfolding lemma for `connDomain`. -/
lemma connDomain_def : connDomain = Ioi 0 := rfl

/-- Measurability of `connDomain`. -/
@[simp]
lemma measurableSet_connDomain : MeasurableSet connDomain := measurableSet_Ioi

/-- Lebesgue measure restricted to the positive connectivity domain $\mathbb{R}_+$. -/
noncomputable def connLebMeasure : Measure ℝ := volume.restrict connDomain

/-- Unfolding lemma for `connLebMeasure`. -/
lemma connLebMeasure_def : connLebMeasure = volume.restrict connDomain := rfl

/-- A probability density $g : \mathbb{R} \to \mathbb{R}$ on $\mathbb{R}_+$ satisfying
nonnegativity on $\mathbb{R}_+$, integrability, and $\int_{\mathbb{R}_+} g(c)\,\mathrm{d}c = 1$. -/
structure IsConnectivityDensity (g : ℝ → ℝ) : Prop where
  /-- Nonnegativity on $\mathbb{R}_+$. -/
  nonneg : ∀ c ∈ connDomain, 0 ≤ g c
  /-- Integrability on $\mathbb{R}_+$ with respect to Lebesgue measure. -/
  integrable : IntegrableOn g connDomain volume
  /-- Unit total mass $\int_{\mathbb{R}_+} g(c)\,\mathrm{d}c = 1$. -/
  integral_eq_one : ∫ c in connDomain, g c = 1

/-- The connectivity-weighted measure $\mathrm{d}\mu(c) = g(c)\,\mathrm{d}c$ on $\mathbb{R}_+$. -/
noncomputable def connMeasure (g : ℝ → ℝ) : Measure ℝ :=
  connLebMeasure.withDensity (fun c ↦ ENNReal.ofReal (g c))

/-- Unfolding lemma for `connMeasure`. -/
lemma connMeasure_def (g : ℝ → ℝ) :
    connMeasure g = connLebMeasure.withDensity (fun c ↦ ENNReal.ofReal (g c)) := rfl

/-- Under `IsConnectivityDensity g`, the weighted measure `connMeasure g` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_connMeasure {g : ℝ → ℝ} (hg : IsConnectivityDensity g) :
    IsProbabilityMeasure (connMeasure g) where
  measure_univ := by
    rw [connMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      connLebMeasure_def]
    have hnn : 0 ≤ᵐ[volume.restrict connDomain] g :=
      ae_restrict_of_forall_mem measurableSet_connDomain hg.nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable hnn, hg.integral_eq_one,
      ENNReal.ofReal_one]

/-- Average connectivity $m_C := \int_{\mathbb{R}_+} c\,g(c)\,\mathrm{d}c$. -/
noncomputable def meanConnectivity (g : ℝ → ℝ) : ℝ :=
  ∫ c in connDomain, c * g c

/-- Unfolding lemma for `meanConnectivity`. -/
lemma meanConnectivity_def (g : ℝ → ℝ) :
    meanConnectivity g = ∫ c in connDomain, c * g c := rfl

/-! ### 2. Binary Kinetic States, Marginals, and Weighted Fractions -/

/-- A binary kinetic state $(p, q)$ on $\mathbb{R}_+$ representing densities of agents with
opinions $w = +1$ and $w = -1$, normalized so that
$\int_{\mathbb{R}_+} (p(c) + q(c))\,\mathrm{d}c = 1$. -/
structure IsKineticState (p q : ℝ → ℝ) : Prop where
  /-- Nonnegativity of $p$ on $\mathbb{R}_+$. -/
  nonneg_pos : ∀ c ∈ connDomain, 0 ≤ p c
  /-- Nonnegativity of $q$ on $\mathbb{R}_+$. -/
  nonneg_neg : ∀ c ∈ connDomain, 0 ≤ q c
  /-- Integrability of $p$ on $\mathbb{R}_+$. -/
  integrable_pos : IntegrableOn p connDomain volume
  /-- Integrability of $q$ on $\mathbb{R}_+$. -/
  integrable_neg : IntegrableOn q connDomain volume
  /-- Normalization $\int_{\mathbb{R}_+} (p(c) + q(c))\,\mathrm{d}c = 1$. -/
  integral_add_eq_one : ∫ c in connDomain, (p c + q c) = 1

/-- Total probability $\hat{p} := \int_{\mathbb{R}_+} p(c)\,\mathrm{d}c$ of opinion $w = +1$. -/
noncomputable def opinionMarginalPos (p : ℝ → ℝ) : ℝ :=
  ∫ c in connDomain, p c

/-- Total probability $\hat{q} := \int_{\mathbb{R}_+} q(c)\,\mathrm{d}c$ of opinion $w = -1$. -/
noncomputable def opinionMarginalNeg (q : ℝ → ℝ) : ℝ :=
  ∫ c in connDomain, q c

/-- Connectivity marginal $g(c) := p(c) + q(c)$. -/
def connMarginal (p q : ℝ → ℝ) (c : ℝ) : ℝ := p c + q c

/-- Conservation identity $\hat{p} + \hat{q} = 1$ for any binary kinetic state. -/
theorem opinionMarginalPos_add_neg {p q : ℝ → ℝ} (h : IsKineticState p q) :
    opinionMarginalPos p + opinionMarginalNeg q = 1 := by
  unfold opinionMarginalPos opinionMarginalNeg
  rw [← integral_add h.integrable_pos h.integrable_neg]
  exact h.integral_add_eq_one

/-- The connectivity marginal $g = p + q$ of a kinetic state is a connectivity density. -/
theorem isConnectivityDensity_connMarginal {p q : ℝ → ℝ} (h : IsKineticState p q) :
    IsConnectivityDensity (connMarginal p q) where
  nonneg c hc := add_nonneg (h.nonneg_pos c hc) (h.nonneg_neg c hc)
  integrable := h.integrable_pos.add h.integrable_neg
  integral_eq_one := h.integral_add_eq_one

/-- Conditional opinion fraction $\tilde{p}(c) := p(c) / g(c)$ for $w = +1$. -/
noncomputable def weightedPos (p g : ℝ → ℝ) (c : ℝ) : ℝ := p c / g c

/-- Conditional opinion fraction $\tilde{q}(c) := q(c) / g(c)$ for $w = -1$. -/
noncomputable def weightedNeg (q g : ℝ → ℝ) (c : ℝ) : ℝ := q c / g c

/-- Pointwise partition of unity $\tilde{p}(c) + \tilde{q}(c) = 1$ whenever
$g(c) = p(c) + q(c) \ne 0$. -/
lemma weightedPos_add_weightedNeg {p q : ℝ → ℝ} {c : ℝ} (hg : connMarginal p q c ≠ 0) :
    weightedPos p (connMarginal p q) c + weightedNeg q (connMarginal p q) c = 1 := by
  unfold weightedPos weightedNeg connMarginal at *
  rw [← add_div, div_self hg]

/-- Local average opinion $m_w(c) := 2\tilde{p}(c) - 1$ for connectivity $c$. -/
def localMeanOpinion (ptilde : ℝ → ℝ) (c : ℝ) : ℝ := 2 * ptilde c - 1

/-- Total average opinion $M_w := \int_{\mathbb{R}_+} m_w(c) g(c)\,\mathrm{d}c$ across the
network. -/
noncomputable def totalMeanOpinion (mw g : ℝ → ℝ) : ℝ :=
  ∫ c in connDomain, mw c * g c

/-- Identity $M_w^\infty = 2\tilde{p}^\infty - 1$ for a constant stationary fraction
$\tilde{p}^\infty$. -/
theorem totalMeanOpinion_const {g : ℝ → ℝ} (hg : IsConnectivityDensity g) (pInf : ℝ) :
    totalMeanOpinion (localMeanOpinion (fun _ ↦ pInf)) g = 2 * pInf - 1 := by
  unfold totalMeanOpinion localMeanOpinion
  rw [integral_const_mul, hg.integral_eq_one, mul_one]

/-! ### 3. Two-Against-One Nonlocal Allen-Cahn Operators and Assumptions -/

/-- Ternary interaction rate $\Gamma(c) := \int_{\mathbb{R}_+^2} \omega(c, c_*, c_{**})
g(c_*) g(c_{**})\,\mathrm{d}c_*\,\mathrm{d}c_{**}$. -/
noncomputable def ternaryRate (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂

/-- Unfolding lemma for `ternaryRate`. -/
lemma ternaryRate_def (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    ternaryRate ω g c = ∫ c₁ in connDomain, ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ := rfl

/-- Nonlocal diffusion operator $\mathcal{D}(p)(c)$ specialized to a ternary kernel $\omega$ and
connectivity density $g$. -/
noncomputable def nonlocalAllenCahnDiff (ω : ℝ → ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, ∫ c₂ in connDomain,
    ω c c₁ c₂ *
      ((p c₁ * p c₂ - (p c) ^ 2) * (1 - p c) -
        p c * ((1 - p c₁) * (1 - p c₂) - (1 - p c) ^ 2)) *
      g c₁ * g c₂

/-- Unfolding lemma for `nonlocalAllenCahnDiff`. -/
lemma nonlocalAllenCahnDiff_def (ω : ℝ → ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) :
    nonlocalAllenCahnDiff ω g p c =
      ∫ c₁ in connDomain, ∫ c₂ in connDomain,
        ω c c₁ c₂ *
          ((p c₁ * p c₂ - (p c) ^ 2) * (1 - p c) -
            p c * ((1 - p c₁) * (1 - p c₂) - (1 - p c) ^ 2)) *
          g c₁ * g c₂ := rfl

/-- Full right-hand side $\mathcal{D}(p)(c) + \Gamma(c)\,p(c)(1 - p(c))(2p(c) - 1)$ of the
nonlocal Allen-Cahn equation. -/
noncomputable def allenCahnRhs (ω : ℝ → ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) : ℝ :=
  nonlocalAllenCahnDiff ω g p c + ternaryRate ω g c * (p c * (1 - p c) * (2 * p c - 1))

/-- Unfolding lemma for `allenCahnRhs`. -/
lemma allenCahnRhs_def (ω : ℝ → ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) :
    allenCahnRhs ω g p c =
      nonlocalAllenCahnDiff ω g p c + ternaryRate ω g c * (p c * (1 - p c) * (2 * p c - 1)) :=
  rfl

/-- Formal Gateaux derivative $\mathcal{D}'(p)k(c)$ of the nonlocal operator $\mathcal{D}$ at $p$
in direction $k$. -/
noncomputable def allenCahnDiffDeriv (ω : ℝ → ℝ → ℝ → ℝ) (g p k : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, ∫ c₂ in connDomain,
    ω c c₁ c₂ * g c₁ * g c₂ *
      ((p c₁ * k c₂ + p c₂ * k c₁ - 2 * p c * k c) * (1 - p c) -
        k c * (p c₁ * p c₂ - (p c) ^ 2) -
        k c * ((1 - p c₁) * (1 - p c₂) - (1 - p c) ^ 2) +
        p c * (k c₁ * (1 - p c₂) + (1 - p c₁) * k c₂ - 2 * (1 - p c) * k c))

/-- Unfolding lemma for `allenCahnDiffDeriv`. -/
lemma allenCahnDiffDeriv_def (ω : ℝ → ℝ → ℝ → ℝ) (g p k : ℝ → ℝ) (c : ℝ) :
    allenCahnDiffDeriv ω g p k c =
      ∫ c₁ in connDomain, ∫ c₂ in connDomain,
        ω c c₁ c₂ * g c₁ * g c₂ *
          ((p c₁ * k c₂ + p c₂ * k c₁ - 2 * p c * k c) * (1 - p c) -
            k c * (p c₁ * p c₂ - (p c) ^ 2) -
            k c * ((1 - p c₁) * (1 - p c₂) - (1 - p c) ^ 2) +
            p c * (k c₁ * (1 - p c₂) + (1 - p c₁) * k c₂ - 2 * (1 - p c) * k c)) := rfl

/-- Marginalized binary kernel $G(c, c_*) := \int_{\mathbb{R}_+} \omega(c, c_*, c_{**})
g(c_{**})\,\mathrm{d}c_{**}$. -/
noncomputable def averagedKernel (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c c₁ : ℝ) : ℝ :=
  ∫ c₂ in connDomain, ω c c₁ c₂ * g c₂

/-- Unfolding lemma for `averagedKernel`. -/
lemma averagedKernel_def (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c c₁ : ℝ) :
    averagedKernel ω g c c₁ = ∫ c₂ in connDomain, ω c c₁ c₂ * g c₂ := rfl

/-- Resolvent kernel $G_\lambda(c, c_*) := \frac{G(c, c_*)}{\lambda + \Gamma(c)/2}$. -/
noncomputable def resolventKernel (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (lam c c₁ : ℝ) : ℝ :=
  averagedKernel ω g c c₁ / (lam + ternaryRate ω g c / 2)

/-- Unfolding lemma for `resolventKernel`. -/
lemma resolventKernel_def (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (lam c c₁ : ℝ) :
    resolventKernel ω g lam c c₁ = averagedKernel ω g c c₁ / (lam + ternaryRate ω g c / 2) := rfl

/-- Assumption 1: the ternary interaction kernel $\omega$ is strictly positive on $\mathbb{R}_+^3$
and symmetric in the two influencing agents $(c_*, c_{**})$. -/
structure Assumption1 (ω : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- Strict positivity $\omega(c, c_*, c_{**}) > 0$ on $\mathbb{R}_+^3$. -/
  pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, ∀ c₂ ∈ connDomain, 0 < ω c c₁ c₂
  /-- Symmetry $\omega(c, c_*, c_{**}) = \omega(c, c_{**}, c_*)$ in the influencing agents. -/
  symm : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, ∀ c₂ ∈ connDomain, ω c c₁ c₂ = ω c c₂ c₁

/-- Assumption 2: $\omega$ satisfies Assumption 1 and belongs to
$L^\infty(\mathbb{R}_+^3, \mu \times \mu \times \mu)$ for $\mathrm{d}\mu = g(c)\,\mathrm{d}c$. -/
structure Assumption2 (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop extends Assumption1 ω where
  /-- Essential boundedness of $\omega$ with respect to $\mu \times \mu \times \mu$. -/
  mem_Linf : eLpNorm (fun p : ℝ × ℝ × ℝ ↦ ω p.1 p.2.1 p.2.2) ⊤
    ((connMeasure g).prod ((connMeasure g).prod (connMeasure g))) < ⊤

/-! ### 4. Linear Scattering Operators and Assumptions 3--5 -/

/-- Collision rate $\Gamma_B(c) := \int_{\mathbb{R}_+} B(c, c_*) g(c_*)\,\mathrm{d}c_*$ for a binary
interaction kernel $B$. -/
noncomputable def scatteringRate (B : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, B c c₁ * g c₁

/-- Unfolding lemma for `scatteringRate`. -/
lemma scatteringRate_def (B : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    scatteringRate B g c = ∫ c₁ in connDomain, B c c₁ * g c₁ := rfl

/-- Linear integral scattering operator $(\mathcal{T}_B k)(c) :=
\int_{\mathbb{R}_+} B(c, c_*) k(c_*) g(c_*)\,\mathrm{d}c_*$. -/
noncomputable def scatteringOp (B : ℝ → ℝ → ℝ) (g k : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, B c c₁ * k c₁ * g c₁

/-- Unfolding lemma for `scatteringOp`. -/
lemma scatteringOp_def (B : ℝ → ℝ → ℝ) (g k : ℝ → ℝ) (c : ℝ) :
    scatteringOp B g k c = ∫ c₁ in connDomain, B c c₁ * k c₁ * g c₁ := rfl

/-- Formal $L^2(\mu)$-adjoint operator $(\mathcal{T}_B^* m)(c) :=
\int_{\mathbb{R}_+} B(c_*, c) m(c_*) g(c_*)\,\mathrm{d}c_*$. -/
noncomputable def scatteringAdjointOp (B : ℝ → ℝ → ℝ) (g m : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, B c₁ c * m c₁ * g c₁

/-- Unfolding lemma for `scatteringAdjointOp`. -/
lemma scatteringAdjointOp_def (B : ℝ → ℝ → ℝ) (g m : ℝ → ℝ) (c : ℝ) :
    scatteringAdjointOp B g m c = ∫ c₁ in connDomain, B c₁ c * m c₁ * g c₁ := rfl

/-- Right-hand side $(\mathcal{T}_B p)(c) - \Gamma_B(c) p(c)$ of the linear scattering equation. -/
noncomputable def scatteringRhs (B : ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) : ℝ :=
  scatteringOp B g p c - scatteringRate B g c * p c

/-- Unfolding lemma for `scatteringRhs`. -/
lemma scatteringRhs_def (B : ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) :
    scatteringRhs B g p c = scatteringOp B g p c - scatteringRate B g c * p c := rfl

/-- Assumption 3: the binary interaction kernel $B$ is strictly positive on $\mathbb{R}_+^2$ and
belongs to $L^\infty(\mathbb{R}_+^2, \mu \times \mu)$. -/
structure Assumption3 (B : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  /-- Strict positivity $B(c, c_*) > 0$ on $\mathbb{R}_+^2$. -/
  pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < B c c₁
  /-- Essential boundedness $B \in L^\infty(\mathbb{R}_+^2, \mu \times \mu)$. -/
  mem_Linf : eLpNorm (Function.uncurry B) ⊤ ((connMeasure g).prod (connMeasure g)) < ⊤

/-- Assumption 4: the continuous-opinion kernels $B, K$ are strictly positive on $\mathbb{R}_+^2$
and their product $BK(c, c_*) := B(c, c_*)K(c, c_*)$ belongs to
$L^\infty(\mathbb{R}_+^2, \mu \times \mu)$. -/
structure Assumption4 (B K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  /-- Strict positivity $B(c, c_*) > 0$ on $\mathbb{R}_+^2$. -/
  pos_B : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < B c c₁
  /-- Strict positivity $K(c, c_*) > 0$ on $\mathbb{R}_+^2$. -/
  pos_K : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K c c₁
  /-- Essential boundedness $BK \in L^\infty(\mathbb{R}_+^2, \mu \times \mu)$. -/
  mem_Linf : eLpNorm (fun p : ℝ × ℝ ↦ B p.1 p.2 * K p.1 p.2) ⊤
    ((connMeasure g).prod (connMeasure g)) < ⊤

/-- Normalized connectivity transition kernel $P_g(c, c_*) := P(c \mid c_*) / g(c)$. -/
noncomputable def normalizedTransitionKernel (P : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c c₁ : ℝ) : ℝ :=
  P c c₁ / g c

/-- Unfolding lemma for `normalizedTransitionKernel`. -/
lemma normalizedTransitionKernel_def (P : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c c₁ : ℝ) :
    normalizedTransitionKernel P g c c₁ = P c c₁ / g c := rfl

/-- Assumption 5: the stationary normalized transition kernel $P_g^\infty(c, c_*) = P(c \mid c_*) /
g^\infty(c)$ is strictly positive on $\mathbb{R}_+^2$ and belongs to
$L^\infty(\mathbb{R}_+^2, \mu^\infty \times \mu^\infty)$. -/
structure Assumption5 (P : ℝ → ℝ → ℝ) (gInf : ℝ → ℝ) : Prop where
  /-- Strict positivity $P_g^\infty(c, c_*) > 0$ on $\mathbb{R}_+^2$. -/
  pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < normalizedTransitionKernel P gInf c c₁
  /-- Essential boundedness
  $P_g^\infty \in L^\infty(\mathbb{R}_+^2, \mu^\infty \times \mu^\infty)$. -/
  mem_Linf : eLpNorm (Function.uncurry (normalizedTransitionKernel P gInf)) ⊤
    ((connMeasure gInf).prod (connMeasure gInf)) < ⊤

end Papers.arxiv_2407_03375
