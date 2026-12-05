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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_03375.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Allen-Cahn Derivation and Linear Stability Analysis

Formalization of Section 2 (`\label{sec:allen_cahn}` and `\label{sec:lin_stab}`) of Burger,
Loy, and Rossi, *"Asymptotic and stability analysis of kinetic models for opinion formation on
networks: an Allen-Cahn approach"* (`arXiv:2407.03375v1`), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2407_03375.boltzmann_kernel_eq_allenCahn_kernel`,
  `Papers.arxiv_2407_03375.boltzmann_c_strong_rhs_eq_allenCahnRhs`,
  `Papers.arxiv_2407_03375.macroscopic_opinion_ode_indep`:
  algebraic decomposition separating nonlocal diffusion from the cubic Allen-Cahn reaction term,
  derivation of `allenCahnRhs` from the two-against-one Boltzmann equation, and the macroscopic
  ODE $\frac{\mathrm{d}\hat{p}}{\mathrm{d}t} = \frac{\eta}{3} m_C^2 \hat{p}(1-\hat{p})(2\hat{p}-1)$
  under statistical independence for $\omega(c, c_\ast, c_{\ast\ast}) = c_\ast c_{\ast\ast}$.
* `Papers.arxiv_2407_03375.nonlocalAllenCahnDiff_const`,
  `Papers.arxiv_2407_03375.allenCahnRhs_zero`, `Papers.arxiv_2407_03375.allenCahnRhs_one`,
  `Papers.arxiv_2407_03375.allenCahnRhs_half`:
  annihilation of constants by $\mathcal{D}$ and stationarity of $\tilde{p}_0 = 0$,
  $\tilde{p}_1 = 1$, and $\tilde{p}_2 = 1/2$.
* `Papers.arxiv_2407_03375.hasDerivAt_nonlocalAllenCahnDiff`,
  `Papers.arxiv_2407_03375.allenCahnLinearized_zero`,
  `Papers.arxiv_2407_03375.allenCahnLinearized_one`,
  `Papers.arxiv_2407_03375.allenCahnLinearized_half`,
  `Papers.arxiv_2407_03375.allenCahnLinearized_half_eigenvalue_iff`:
  Gateaux differentiability of $\mathcal{D}$ and explicit evaluation of the linearized operator
  at $0$, $1$, and $1/2$ via symmetry and Fubini's theorem.
* `Papers.arxiv_2407_03375.averagedKernel_eLpNorm_top_lt_top`,
  `Papers.arxiv_2407_03375.ternaryRate_eLpNorm_top_lt_top`,
  `Papers.arxiv_2407_03375.resolventKernel_eLpNorm_top_lt_top`,
  `Papers.arxiv_2407_03375.no_neg_eigenvalue_const_perturbation`:
  positivity and $L^\infty$ regularity of $G$, $\Gamma$, and $G_\lambda$ under Assumption 2, and
  non-existence of negative eigenvalues $\lambda < 0$ for constant perturbations.
-/

@[expose] public section

namespace Papers.arxiv_2407_03375

open MeasureTheory Set
open scoped ENNReal

private lemma sFinite_connLebMeasure : SFinite connLebMeasure := by
  rw [connLebMeasure_def]
  infer_instance

/-! ### 1. Derivation of the Nonlocal Allen-Cahn Equation and Macroscopic ODE -/

/-- Observable test function $\varphi(w) = (w + 1)/2$ selecting opinion $w = +1$. -/
noncomputable def opinionTestPos (w : ℝ) : ℝ := (w + 1) / 2

@[simp]
lemma opinionTestPos_one : opinionTestPos 1 = 1 := by
  simp [opinionTestPos]

@[simp]
lemma opinionTestPos_neg_one : opinionTestPos (-1) = 0 := by
  simp [opinionTestPos]

/-- Discrete summation over $(w, w_{\ast\ast}) \in \{-1, 1\}^2$ in the $c$-strong Boltzmann
collision operator with $\varphi(w) = (w + 1)/2$, $f(1, c) = p(c)$,
and $f(-1, c) = q(c)$. -/
lemma boltzmann_binary_opinion_sum (p q : ℝ → ℝ) (c c₁ c₂ : ℝ) :
    (opinionTestPos 1 - opinionTestPos 1) * p c * p c₁ * p c₂ +
      (opinionTestPos (-1) - opinionTestPos 1) * p c * q c₁ * q c₂ +
      (opinionTestPos 1 - opinionTestPos (-1)) * q c * p c₁ * p c₂ +
      (opinionTestPos (-1) - opinionTestPos (-1)) * q c * q c₁ * q c₂ =
    q c * p c₁ * p c₂ - p c * q c₁ * q c₂ := by
  simp only [opinionTestPos_one, opinionTestPos_neg_one]
  ring

/-- Algebraic kernel identity separating the nonlocal diffusion kernel from the cubic
Allen-Cahn reaction term (`\label{eq:Allen_Cahn}`--`\label{def.D}`). -/
theorem boltzmann_kernel_eq_allenCahn_kernel (p : ℝ → ℝ) (c c₁ c₂ : ℝ) :
    (1 - p c) * (p c₁ * p c₂) - p c * ((1 - p c₁) * (1 - p c₂)) =
      ((p c₁ * p c₂ - (p c) ^ 2) * (1 - p c) -
        p c * ((1 - p c₁) * (1 - p c₂) - (1 - p c) ^ 2)) +
      p c * (1 - p c) * (2 * p c - 1) := by
  ring

/-- Pointwise identity expressing the binary-opinion Boltzmann collision kernel divided by $g(c)$
in terms of the conditional opinion fraction $\tilde{p}(c) = p(c)/g(c)$ when $g = p + q$. -/
lemma boltzmann_collision_integrand_weighted {p q : ℝ → ℝ} {c c₁ c₂ : ℝ}
    (hgc : connMarginal p q c ≠ 0) (hgc₁ : connMarginal p q c₁ ≠ 0)
    (hgc₂ : connMarginal p q c₂ ≠ 0) :
    (q c * p c₁ * p c₂ - p c * q c₁ * q c₂) / connMarginal p q c =
      let g := connMarginal p q
      let pt := weightedPos p g
      (((pt c₁ * pt c₂ - (pt c) ^ 2) * (1 - pt c) -
        pt c * ((1 - pt c₁) * (1 - pt c₂) - (1 - pt c) ^ 2)) +
        pt c * (1 - pt c) * (2 * pt c - 1)) * g c₁ * g c₂ := by
  have hcm : ∀ x, connMarginal p q x = p x + q x := fun _ ↦ rfl
  have hwp : ∀ x, weightedPos p (connMarginal p q) x = p x / (p x + q x) := fun _ ↦ rfl
  rw [hcm] at hgc hgc₁ hgc₂
  dsimp only
  rw [hcm, hcm, hcm, hwp, hwp, hwp]
  field_simp [hgc, hgc₁, hgc₂]
  ring

/-- Integral derivation from the $c$-strong Boltzmann equation with
test function $\varphi(w) = (w + 1)/2$ to the nonlocal Allen-Cahn operator `allenCahnRhs` after
dividing by $g = p + q$. -/
theorem boltzmann_c_strong_rhs_eq_allenCahnRhs
    {ω : ℝ → ℝ → ℝ → ℝ} {p q : ℝ → ℝ} {η c : ℝ}
    (hc : c ∈ connDomain)
    (hg_pos : ∀ x ∈ connDomain, 0 < connMarginal p q x)
    (h_diff_int : ∀ c₁ ∈ connDomain,
      IntegrableOn (fun c₂ ↦ ω c c₁ c₂ *
        ((weightedPos p (connMarginal p q) c₁ * weightedPos p (connMarginal p q) c₂ -
            (weightedPos p (connMarginal p q) c) ^ 2) *
          (1 - weightedPos p (connMarginal p q) c) -
          weightedPos p (connMarginal p q) c *
            ((1 - weightedPos p (connMarginal p q) c₁) *
              (1 - weightedPos p (connMarginal p q) c₂) -
              (1 - weightedPos p (connMarginal p q) c) ^ 2)) *
        connMarginal p q c₁ * connMarginal p q c₂) connDomain volume)
    (h_diff_outer : IntegrableOn (fun c₁ ↦ ∫ c₂ in connDomain, ω c c₁ c₂ *
        ((weightedPos p (connMarginal p q) c₁ * weightedPos p (connMarginal p q) c₂ -
            (weightedPos p (connMarginal p q) c) ^ 2) *
          (1 - weightedPos p (connMarginal p q) c) -
          weightedPos p (connMarginal p q) c *
            ((1 - weightedPos p (connMarginal p q) c₁) *
              (1 - weightedPos p (connMarginal p q) c₂) -
              (1 - weightedPos p (connMarginal p q) c) ^ 2)) *
        connMarginal p q c₁ * connMarginal p q c₂) connDomain volume)
    (h_rate_int : ∀ c₁ ∈ connDomain,
      IntegrableOn (fun c₂ ↦ ω c c₁ c₂ * connMarginal p q c₁ * connMarginal p q c₂)
        connDomain volume)
    (h_rate_outer : IntegrableOn (fun c₁ ↦ ∫ c₂ in connDomain,
      ω c c₁ c₂ * connMarginal p q c₁ * connMarginal p q c₂) connDomain volume) :
    ((η / 3) * ∫ c₁ in connDomain, ∫ c₂ in connDomain,
        ω c c₁ c₂ * (q c * p c₁ * p c₂ - p c * q c₁ * q c₂)) / connMarginal p q c =
      (η / 3) * allenCahnRhs ω (connMarginal p q) (weightedPos p (connMarginal p q)) c := by
  set g := connMarginal p q
  set pt := weightedPos p g
  set r := pt c * (1 - pt c) * (2 * pt c - 1)
  have hgc : g c ≠ 0 := ne_of_gt (hg_pos c hc)
  have h_inner_eq : ∀ c₁ ∈ connDomain,
      (∫ c₂ in connDomain, ω c c₁ c₂ * (q c * p c₁ * p c₂ - p c * q c₁ * q c₂)) / g c =
        (∫ c₂ in connDomain, ω c c₁ c₂ *
          ((pt c₁ * pt c₂ - (pt c) ^ 2) * (1 - pt c) -
            pt c * ((1 - pt c₁) * (1 - pt c₂) - (1 - pt c) ^ 2)) * g c₁ * g c₂) +
        (∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂) * r := by
    intro c₁ hc₁
    rw [← integral_div]
    have h_congr : EqOn
        (fun c₂ ↦ ω c c₁ c₂ * (q c * p c₁ * p c₂ - p c * q c₁ * q c₂) / g c)
        (fun c₂ ↦
          ω c c₁ c₂ *
            ((pt c₁ * pt c₂ - (pt c) ^ 2) * (1 - pt c) -
              pt c * ((1 - pt c₁) * (1 - pt c₂) - (1 - pt c) ^ 2)) * g c₁ * g c₂ +
          ω c c₁ c₂ * g c₁ * g c₂ * r) connDomain := by
      intro c₂ hc₂
      have h1 := boltzmann_collision_integrand_weighted hgc
        (ne_of_gt (hg_pos c₁ hc₁)) (ne_of_gt (hg_pos c₂ hc₂))
      calc
        ω c c₁ c₂ * (q c * p c₁ * p c₂ - p c * q c₁ * q c₂) / g c
            = ω c c₁ c₂ * ((q c * p c₁ * p c₂ - p c * q c₁ * q c₂) / g c) := by ring
        _ = ω c c₁ c₂ *
              ((((pt c₁ * pt c₂ - (pt c) ^ 2) * (1 - pt c) -
                pt c * ((1 - pt c₁) * (1 - pt c₂) - (1 - pt c) ^ 2)) + r) * g c₁ * g c₂) := by
              rw [h1]
        _ = _ := by ring
    rw [setIntegral_congr_fun measurableSet_connDomain h_congr,
      integral_add (h_diff_int c₁ hc₁) ((h_rate_int c₁ hc₁).mul_const r), integral_mul_const]
  rw [mul_div_assoc, ← integral_div]
  have h_outer_congr : EqOn
      (fun c₁ ↦ (∫ c₂ in connDomain, ω c c₁ c₂ * (q c * p c₁ * p c₂ - p c * q c₁ * q c₂)) / g c)
      (fun c₁ ↦
        (∫ c₂ in connDomain, ω c c₁ c₂ *
          ((pt c₁ * pt c₂ - (pt c) ^ 2) * (1 - pt c) -
            pt c * ((1 - pt c₁) * (1 - pt c₂) - (1 - pt c) ^ 2)) * g c₁ * g c₂) +
        (∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂) * r) connDomain := h_inner_eq
  rw [setIntegral_congr_fun measurableSet_connDomain h_outer_congr,
    integral_add h_diff_outer (h_rate_outer.mul_const r), integral_mul_const]
  rfl

/-- For the multiplicative kernel $\omega(c, c_\ast, c_{\ast\ast}) = c_\ast c_{\ast\ast}$, the
ternary interaction rate equals $\Gamma(c) = m_C^2$. -/
theorem ternaryRate_mul_conn (g : ℝ → ℝ) (c : ℝ) :
    ternaryRate (fun _ c₁ c₂ ↦ c₁ * c₂) g c = (meanConnectivity g) ^ 2 := by
  rw [ternaryRate_def, meanConnectivity_def]
  have h_inner : ∀ c₁ : ℝ,
      (∫ c₂ in connDomain, c₁ * c₂ * g c₁ * g c₂) =
        (c₁ * g c₁) * ∫ c₂ in connDomain, c₂ * g c₂ := by
    intro c₁
    have h_eq : (fun c₂ ↦ c₁ * c₂ * g c₁ * g c₂) = (fun c₂ ↦ (c₁ * g c₁) * (c₂ * g c₂)) := by
      ext c₂; ring
    rw [h_eq, integral_const_mul]
  simp_rw [h_inner, integral_mul_const, sq]

/-- Under statistical independence $p(c) = \hat{p}\,g(c)$, $q(c) = (1 - \hat{p})\,g(c)$ with
interaction kernel $\omega(c, c_\ast, c_{\ast\ast}) = c_\ast c_{\ast\ast}$, the macroscopic
Boltzmann collision integral for $\hat{p} = \int_{\mathbb{R}_+} p(c)\,\mathrm{d}c$ evaluates
to $\frac{\eta}{3} m_C^2 \hat{p}(1 - \hat{p})(2\hat{p} - 1)$. -/
theorem macroscopic_boltzmann_rhs_indep {g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (η phat : ℝ) :
    (η / 3) * ∫ c in connDomain, ∫ c₁ in connDomain, ∫ c₂ in connDomain,
      (c₁ * c₂) * (((1 - phat) * g c) * (phat * g c₁) * (phat * g c₂) -
        (phat * g c) * ((1 - phat) * g c₁) * ((1 - phat) * g c₂)) =
    (η / 3) * (meanConnectivity g) ^ 2 * (phat * (1 - phat) * (2 * phat - 1)) := by
  set k := phat * (1 - phat) * (2 * phat - 1)
  have h_fac : ∀ c c₁ c₂ : ℝ,
      (c₁ * c₂) * (((1 - phat) * g c) * (phat * g c₁) * (phat * g c₂) -
        (phat * g c) * ((1 - phat) * g c₁) * ((1 - phat) * g c₂)) =
      k * (g c * ((c₁ * g c₁) * (c₂ * g c₂))) := by
    intro c c₁ c₂; dsimp only [k]; ring
  simp_rw [h_fac, integral_const_mul, integral_mul_const]
  rw [hg.integral_eq_one, one_mul, ← meanConnectivity_def]
  ring

/-- Macroscopic ODE $\frac{\mathrm{d}\hat{p}}{\mathrm{d}t} = \frac{\eta}{3} m_C^2
\hat{p}(1 - \hat{p})(2\hat{p} - 1)$ for a statistically independent state
$p(c, t) = \hat{p}(t) g(c)$ evolving under the two-against-one Boltzmann equation with
$\omega(c, c_\ast, c_{\ast\ast}) = c_\ast c_{\ast\ast}$. -/
theorem macroscopic_opinion_ode_indep {g phat : ℝ → ℝ} (hg : IsConnectivityDensity g)
    {η t phat' : ℝ}
    (h_deriv : HasDerivAt phat phat' t)
    (h_boltz : HasDerivAt (fun s ↦ opinionMarginalPos (fun c ↦ phat s * g c))
      ((η / 3) * ∫ c in connDomain, ∫ c₁ in connDomain, ∫ c₂ in connDomain,
        (c₁ * c₂) * (((1 - phat t) * g c) * (phat t * g c₁) * (phat t * g c₂) -
          (phat t * g c) * ((1 - phat t) * g c₁) * ((1 - phat t) * g c₂))) t) :
    phat' = (η / 3) * (meanConnectivity g) ^ 2 * (phat t * (1 - phat t) * (2 * phat t - 1)) := by
  have h_marg : (fun s ↦ opinionMarginalPos (fun c ↦ phat s * g c)) = phat := by
    ext s
    have h1 : opinionMarginalPos (fun c ↦ phat s * g c) = ∫ c in connDomain, phat s * g c := rfl
    rw [h1, integral_const_mul, hg.integral_eq_one, mul_one]
  rw [h_marg] at h_boltz
  rw [h_deriv.unique h_boltz, macroscopic_boltzmann_rhs_indep hg]

/-! ### 2. Constant Stationary States (`0`, `1`, and `1 / 2`) -/

/-- The nonlocal diffusion operator $\mathcal{D}$ vanishes identically on constant functions. -/
theorem nonlocalAllenCahnDiff_const (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (a c : ℝ) :
    nonlocalAllenCahnDiff ω g (fun _ ↦ a) c = 0 := by
  rw [nonlocalAllenCahnDiff_def]
  have h_zero : ∀ c₁ c₂ : ℝ,
      ω c c₁ c₂ * ((a * a - a ^ 2) * (1 - a) - a * ((1 - a) * (1 - a) - (1 - a) ^ 2)) *
        g c₁ * g c₂ = 0 := by
    intro c₁ c₂; ring
  simp_rw [h_zero, integral_zero]

/-- On a constant state $p \equiv a$, `allenCahnRhs` reduces to the cubic reaction term. -/
theorem allenCahnRhs_const (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (a c : ℝ) :
    allenCahnRhs ω g (fun _ ↦ a) c = ternaryRate ω g c * (a * (1 - a) * (2 * a - 1)) := by
  rw [allenCahnRhs_def, nonlocalAllenCahnDiff_const, zero_add]

/-- Stationarity of the polarized state $\tilde{p}_0 \equiv 0$. -/
theorem allenCahnRhs_zero (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    allenCahnRhs ω g (fun _ ↦ 0) c = 0 := by
  rw [allenCahnRhs_const]; ring

/-- Stationarity of the polarized state $\tilde{p}_1 \equiv 1$. -/
theorem allenCahnRhs_one (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    allenCahnRhs ω g (fun _ ↦ 1) c = 0 := by
  rw [allenCahnRhs_const]; ring

/-- Stationarity of the coexistence state $\tilde{p}_2 \equiv 1/2$. -/
theorem allenCahnRhs_half (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    allenCahnRhs ω g (fun _ ↦ 1 / 2) c = 0 := by
  rw [allenCahnRhs_const]; ring

/-! ### 3. Gateaux Derivative and Linearization at `0`, `1`, and `1 / 2` -/

private def diffKernel (p : ℝ → ℝ) (c c₁ c₂ : ℝ) : ℝ :=
  (p c₁ * p c₂ - (p c) ^ 2) * (1 - p c) - p c * ((1 - p c₁) * (1 - p c₂) - (1 - p c) ^ 2)

private def diffKernelDeriv (p k : ℝ → ℝ) (c c₁ c₂ : ℝ) : ℝ :=
  (p c₁ * k c₂ + p c₂ * k c₁ - 2 * p c * k c) * (1 - p c) -
    k c * (p c₁ * p c₂ - (p c) ^ 2) -
    k c * ((1 - p c₁) * (1 - p c₂) - (1 - p c) ^ 2) +
    p c * (k c₁ * (1 - p c₂) + (1 - p c₁) * k c₂ - 2 * (1 - p c) * k c)

private lemma hasDerivAt_diffKernel (p k : ℝ → ℝ) (c c₁ c₂ ε : ℝ) :
    HasDerivAt (fun t ↦ diffKernel (fun x ↦ p x + t * k x) c c₁ c₂)
      (diffKernelDeriv (fun x ↦ p x + ε * k x) k c c₁ c₂) ε := by
  have hpt : ∀ x : ℝ, HasDerivAt (fun t ↦ p x + t * k x) (k x) ε := fun x ↦ by
    simpa using ((hasDerivAt_id ε).mul_const (k x)).const_add (p x)
  have h1m : ∀ x : ℝ, HasDerivAt (fun t ↦ 1 - (p x + t * k x)) (-k x) ε := fun x ↦ by
    simpa using (hpt x).const_sub 1
  have hterm1 := (((hpt c₁).mul (hpt c₂)).sub ((hpt c).mul (hpt c))).mul (h1m c)
  have hterm2 := (hpt c).mul (((h1m c₁).mul (h1m c₂)).sub ((h1m c).mul (h1m c)))
  convert hterm1.sub hterm2 using 1
  · ext t; dsimp only [diffKernel]; simp only [Pi.mul_apply, Pi.sub_apply]; ring
  · dsimp only [diffKernelDeriv]; simp only [Pi.mul_apply, Pi.sub_apply]; ring

private lemma abs_sub_sq_bound {u v w x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hu : |u| ≤ y) (hv : |v| ≤ z) (hw : |w| ≤ x) :
    |u * v - w ^ 2| ≤ 2 * x ^ 2 * y * z := by
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have h0y : 0 ≤ y := zero_le_one.trans hy
  have h0z : 0 ≤ z := zero_le_one.trans hz
  have h1 : |u| * |v| ≤ x ^ 2 * y * z := by
    calc |u| * |v| = 1 * |u| * |v| := by ring
      _ ≤ x ^ 2 * y * z := by gcongr
  have h2 : |w| ^ 2 ≤ x ^ 2 * y * z := by
    calc |w| ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (abs_nonneg w) hw 2
      _ = x ^ 2 * 1 * 1 := by ring
      _ ≤ x ^ 2 * y * z := by gcongr
  calc |u * v - w ^ 2| ≤ |u * v| + |w ^ 2| := abs_sub _ _
    _ = |u| * |v| + |w| ^ 2 := by rw [abs_mul, abs_pow]
    _ ≤ x ^ 2 * y * z + x ^ 2 * y * z := add_le_add h1 h2
    _ = 2 * x ^ 2 * y * z := by ring

private lemma norm_diffKernel_le (p k : ℝ → ℝ) {ε : ℝ} (hε : |ε| < 1) (c c₁ c₂ : ℝ) :
    ‖diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂‖ ≤
      8 * (1 + |p c| + |k c|) ^ 3 * (1 + |p c₁| + |k c₁|) * (1 + |p c₂| + |k c₂|) := by
  rw [Real.norm_eq_abs]
  set B : ℝ → ℝ := fun x ↦ 1 + |p x| + |k x|
  have hB_ge : ∀ x, 1 ≤ B x := fun x ↦ by
    dsimp only [B]; linarith [abs_nonneg (p x), abs_nonneg (k x)]
  have hP : ∀ x, |p x + ε * k x| ≤ B x := fun x ↦ by
    calc |p x + ε * k x| ≤ |p x| + |ε| * |k x| := by
          simpa only [abs_mul] using abs_add_le (p x) (ε * k x)
      _ ≤ B x := by dsimp only [B]; nlinarith [abs_nonneg (k x)]
  have h1P : ∀ x, |1 - (p x + ε * k x)| ≤ B x := fun x ↦ by
    calc |1 - (p x + ε * k x)| ≤ 1 + (|p x| + |ε| * |k x|) := by
          linarith [abs_sub (1 : ℝ) (p x + ε * k x), abs_add_le (p x) (ε * k x),
            abs_mul ε (k x), (abs_one : |(1 : ℝ)| = 1)]
      _ ≤ B x := by dsimp only [B]; nlinarith [abs_nonneg (k x)]
  set P := fun x ↦ p x + ε * k x
  have hb1 := abs_sub_sq_bound (hB_ge c) (hB_ge c₁) (hB_ge c₂) (hP c₁) (hP c₂) (hP c)
  have hb2 := abs_sub_sq_bound (hB_ge c) (hB_ge c₁) (hB_ge c₂) (h1P c₁) (h1P c₂) (h1P c)
  unfold diffKernel
  have hpos : 0 ≤ B c ^ 3 * B c₁ * B c₂ := by
    have := zero_le_one.trans (hB_ge c)
    have := zero_le_one.trans (hB_ge c₁)
    have := zero_le_one.trans (hB_ge c₂)
    positivity
  calc |((P c₁ * P c₂ - (P c) ^ 2) * (1 - P c) -
          P c * ((1 - P c₁) * (1 - P c₂) - (1 - P c) ^ 2))|
      ≤ |(P c₁ * P c₂ - (P c) ^ 2) * (1 - P c)| +
          |P c * ((1 - P c₁) * (1 - P c₂) - (1 - P c) ^ 2)| := abs_sub _ _
    _ = |P c₁ * P c₂ - (P c) ^ 2| * |1 - P c| +
          |P c| * |(1 - P c₁) * (1 - P c₂) - (1 - P c) ^ 2| := by rw [abs_mul, abs_mul]
    _ ≤ (2 * B c ^ 2 * B c₁ * B c₂) * B c + B c * (2 * B c ^ 2 * B c₁ * B c₂) := by
        gcongr
        · exact h1P c
        · exact hP c
    _ ≤ 8 * B c ^ 3 * B c₁ * B c₂ := by linarith

private lemma norm_diffKernelDeriv_le (p k : ℝ → ℝ) {ε : ℝ} (hε : |ε| < 1) (c c₁ c₂ : ℝ) :
    ‖diffKernelDeriv (fun x ↦ p x + ε * k x) k c c₁ c₂‖ ≤
      16 * (1 + |p c| + |k c|) ^ 3 * (1 + |p c₁| + |k c₁|) * (1 + |p c₂| + |k c₂|) := by
  rw [Real.norm_eq_abs]
  set B : ℝ → ℝ := fun x ↦ 1 + |p x| + |k x|
  have hB_ge : ∀ x, 1 ≤ B x := fun x ↦ by
    dsimp only [B]; linarith [abs_nonneg (p x), abs_nonneg (k x)]
  have hx2 : 1 ≤ B c ^ 2 := one_le_pow₀ (hB_ge c)
  have hP : ∀ x, |p x + ε * k x| ≤ B x := fun x ↦ by
    calc |p x + ε * k x| ≤ |p x| + |ε| * |k x| := by
          simpa only [abs_mul] using abs_add_le (p x) (ε * k x)
      _ ≤ B x := by dsimp only [B]; nlinarith [abs_nonneg (k x)]
  have h1P : ∀ x, |1 - (p x + ε * k x)| ≤ B x := fun x ↦ by
    calc |1 - (p x + ε * k x)| ≤ 1 + (|p x| + |ε| * |k x|) := by
          linarith [abs_sub (1 : ℝ) (p x + ε * k x), abs_add_le (p x) (ε * k x),
            abs_mul ε (k x), (abs_one : |(1 : ℝ)| = 1)]
      _ ≤ B x := by dsimp only [B]; nlinarith [abs_nonneg (k x)]
  have hK : ∀ x, |k x| ≤ B x := fun x ↦ by
    dsimp only [B]; linarith [abs_nonneg (p x)]
  set P := fun x ↦ p x + ε * k x
  have hprod_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ B c₁ → b ≤ B c₂ →
      a * b ≤ B c ^ 2 * B c₁ * B c₂ := fun a b ha hb ha1 hb2 ↦ by
    calc a * b = 1 * a * b := by ring
      _ ≤ B c ^ 2 * B c₁ * B c₂ := by gcongr
  have hcc_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ B c → b ≤ B c →
      a * b ≤ B c ^ 2 * B c₁ * B c₂ := fun a b ha hb ha1 hb2 ↦ by
    calc a * b ≤ B c * B c := by gcongr
      _ = B c ^ 2 * 1 * 1 := by ring
      _ ≤ B c ^ 2 * B c₁ * B c₂ := by
        gcongr
        · exact hB_ge c₁
        · exact hB_ge c₂
  have ht1 : |(P c₁ * k c₂ + P c₂ * k c₁ - 2 * P c * k c) * (1 - P c)| ≤
      4 * B c ^ 3 * B c₁ * B c₂ := by
    have h_in : |P c₁ * k c₂ + P c₂ * k c₁ - 2 * P c * k c| ≤ 4 * B c ^ 2 * B c₁ * B c₂ := by
      have h1 := abs_sub (P c₁ * k c₂ + P c₂ * k c₁) (2 * P c * k c)
      have h2 := abs_add_le (P c₁ * k c₂) (P c₂ * k c₁)
      rw [abs_mul, abs_mul] at h1 h2
      simp only [Nat.abs_ofNat] at h1
      have := hprod_le _ _ (abs_nonneg _) (abs_nonneg _) (hP c₁) (hK c₂)
      have := hprod_le _ _ (abs_nonneg _) (abs_nonneg _) (hK c₁) (hP c₂)
      have := hcc_le _ _ (abs_nonneg _) (abs_nonneg _) (hP c) (hK c)
      linarith
    rw [abs_mul]
    calc |P c₁ * k c₂ + P c₂ * k c₁ - 2 * P c * k c| * |1 - P c|
        ≤ (4 * B c ^ 2 * B c₁ * B c₂) * B c := by gcongr; exact h1P c
      _ = 4 * B c ^ 3 * B c₁ * B c₂ := by ring
  have ht2 : |k c * (P c₁ * P c₂ - (P c) ^ 2)| ≤ 2 * B c ^ 3 * B c₁ * B c₂ := by
    rw [abs_mul]
    have hb1 := abs_sub_sq_bound (hB_ge c) (hB_ge c₁) (hB_ge c₂) (hP c₁) (hP c₂) (hP c)
    calc |k c| * |P c₁ * P c₂ - (P c) ^ 2|
        ≤ B c * (2 * B c ^ 2 * B c₁ * B c₂) := by gcongr; exact hK c
      _ = 2 * B c ^ 3 * B c₁ * B c₂ := by ring
  have ht3 : |k c * ((1 - P c₁) * (1 - P c₂) - (1 - P c) ^ 2)| ≤ 2 * B c ^ 3 * B c₁ * B c₂ := by
    rw [abs_mul]
    have hb2 := abs_sub_sq_bound (hB_ge c) (hB_ge c₁) (hB_ge c₂) (h1P c₁) (h1P c₂) (h1P c)
    calc |k c| * |(1 - P c₁) * (1 - P c₂) - (1 - P c) ^ 2|
        ≤ B c * (2 * B c ^ 2 * B c₁ * B c₂) := by gcongr; exact hK c
      _ = 2 * B c ^ 3 * B c₁ * B c₂ := by ring
  have ht4 : |P c * (k c₁ * (1 - P c₂) + (1 - P c₁) * k c₂ - 2 * (1 - P c) * k c)| ≤
      4 * B c ^ 3 * B c₁ * B c₂ := by
    have h_in : |k c₁ * (1 - P c₂) + (1 - P c₁) * k c₂ - 2 * (1 - P c) * k c| ≤
        4 * B c ^ 2 * B c₁ * B c₂ := by
      have h1 := abs_sub (k c₁ * (1 - P c₂) + (1 - P c₁) * k c₂) (2 * (1 - P c) * k c)
      have h2 := abs_add_le (k c₁ * (1 - P c₂)) ((1 - P c₁) * k c₂)
      rw [abs_mul, abs_mul] at h1 h2
      simp only [Nat.abs_ofNat] at h1
      have := hprod_le _ _ (abs_nonneg _) (abs_nonneg _) (hK c₁) (h1P c₂)
      have := hprod_le _ _ (abs_nonneg _) (abs_nonneg _) (h1P c₁) (hK c₂)
      have := hcc_le _ _ (abs_nonneg _) (abs_nonneg _) (h1P c) (hK c)
      linarith
    rw [abs_mul]
    calc |P c| * |k c₁ * (1 - P c₂) + (1 - P c₁) * k c₂ - 2 * (1 - P c) * k c|
        ≤ B c * (4 * B c ^ 2 * B c₁ * B c₂) := by gcongr; exact hP c
      _ = 4 * B c ^ 3 * B c₁ * B c₂ := by ring
  unfold diffKernelDeriv
  set t1 := (P c₁ * k c₂ + P c₂ * k c₁ - 2 * P c * k c) * (1 - P c)
  set t2 := k c * (P c₁ * P c₂ - (P c) ^ 2)
  set t3 := k c * ((1 - P c₁) * (1 - P c₂) - (1 - P c) ^ 2)
  set t4 := P c * (k c₁ * (1 - P c₂) + (1 - P c₁) * k c₂ - 2 * (1 - P c) * k c)
  have hpos : 0 ≤ B c ^ 3 * B c₁ * B c₂ := by
    have := zero_le_one.trans (hB_ge c)
    have := zero_le_one.trans (hB_ge c₁)
    have := zero_le_one.trans (hB_ge c₂)
    positivity
  calc |t1 - t2 - t3 + t4| ≤ |t1 - t2 - t3| + |t4| := abs_add_le _ _
    _ ≤ |t1 - t2| + |t3| + |t4| := by linarith [abs_sub (t1 - t2) t3]
    _ ≤ |t1| + |t2| + |t3| + |t4| := by linarith [abs_sub t1 t2]
    _ ≤ 16 * B c ^ 3 * B c₁ * B c₂ := by linarith

private lemma aestronglyMeasurable_diffKernel_slice
    {ω : ℝ → ℝ → ℝ → ℝ} {g p k : ℝ → ℝ} {c c₁ ε : ℝ}
    (hp_meas : AEStronglyMeasurable p connLebMeasure)
    (hk_meas : AEStronglyMeasurable k connLebMeasure)
    (hω₁ : AEStronglyMeasurable (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂) connLebMeasure) :
    AEStronglyMeasurable
      (fun c₂ ↦ ω c c₁ c₂ * diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂ * g c₁ * g c₂)
      connLebMeasure := by
  have h_eq : (fun c₂ ↦ ω c c₁ c₂ * diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂ * g c₁ * g c₂) =
      fun c₂ ↦ (ω c c₁ c₂ * g c₁ * g c₂) * diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂ := by
    ext c₂; ring
  rw [h_eq]
  have hP_meas : AEStronglyMeasurable (fun x ↦ p x + ε * k x) connLebMeasure :=
    hp_meas.add (hk_meas.const_mul ε)
  refine hω₁.mul ?_
  unfold diffKernel
  fun_prop

private lemma integrable_diffKernel_slice
    {ω : ℝ → ℝ → ℝ → ℝ} {g p k : ℝ → ℝ} {c c₁ ε : ℝ} (hε : |ε| < 1)
    (hp_meas : AEStronglyMeasurable p connLebMeasure)
    (hk_meas : AEStronglyMeasurable k connLebMeasure)
    (hω₁ : AEStronglyMeasurable (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂) connLebMeasure)
    (hW₁ : Integrable (fun c₂ ↦
      |ω c c₁ c₂ * g c₁ * g c₂| * (1 + |p c₁| + |k c₁|) * (1 + |p c₂| + |k c₂|))
      connLebMeasure) :
    Integrable
      (fun c₂ ↦ ω c c₁ c₂ * diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂ * g c₁ * g c₂)
      connLebMeasure := by
  refine (hW₁.const_mul (8 * (1 + |p c| + |k c|) ^ 3)).mono'
    (aestronglyMeasurable_diffKernel_slice hp_meas hk_meas hω₁) ?_
  refine Filter.Eventually.of_forall fun c₂ ↦ ?_
  have h_eq : ω c c₁ c₂ * diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂ * g c₁ * g c₂ =
      (ω c c₁ c₂ * g c₁ * g c₂) * diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂ := by ring
  rw [h_eq, norm_mul, Real.norm_eq_abs]
  calc |ω c c₁ c₂ * g c₁ * g c₂| *
        ‖diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂‖
      ≤ |ω c c₁ c₂ * g c₁ * g c₂| *
          (8 * (1 + |p c| + |k c|) ^ 3 * (1 + |p c₁| + |k c₁|) * (1 + |p c₂| + |k c₂|)) := by
        gcongr; exact norm_diffKernel_le p k hε c c₁ c₂
    _ = 8 * (1 + |p c| + |k c|) ^ 3 *
          (|ω c c₁ c₂ * g c₁ * g c₂| * (1 + |p c₁| + |k c₁|) * (1 + |p c₂| + |k c₂|)) := by ring

/-- Gateaux differentiability of the nonlocal diffusion operator $\mathcal{D}$ at $p$ in
direction $k$ under dominated polynomial moment integrability on
$\mathbb{R}_+^2$. -/
theorem hasDerivAt_nonlocalAllenCahnDiff
    {ω : ℝ → ℝ → ℝ → ℝ} {g p k : ℝ → ℝ} {c : ℝ}
    (hp_meas : AEStronglyMeasurable p connLebMeasure)
    (hk_meas : AEStronglyMeasurable k connLebMeasure)
    (hωg_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure))
    (h_dom : Integrable (fun q : ℝ × ℝ ↦
      |ω c q.1 q.2 * g q.1 * g q.2| * (1 + |p q.1| + |k q.1|) * (1 + |p q.2| + |k q.2|))
      (connLebMeasure.prod connLebMeasure)) :
    HasDerivAt (fun ε ↦ nonlocalAllenCahnDiff ω g (fun x ↦ p x + ε * k x) c)
      (allenCahnDiffDeriv ω g p k c) 0 := by
  have : SFinite connLebMeasure := sFinite_connLebMeasure
  set C₀ := 16 * (1 + |p c| + |k c|) ^ 3
  set W : ℝ × ℝ → ℝ := fun q ↦
    |ω c q.1 q.2 * g q.1 * g q.2| * (1 + |p q.1| + |k q.1|) * (1 + |p q.2| + |k q.2|)
  have hW_nonneg : ∀ q : ℝ × ℝ, 0 ≤ W q := fun q ↦ by dsimp only [W]; positivity
  have h_prod := (integrable_prod_iff h_dom.aestronglyMeasurable).mp h_dom
  have hW_outer_int : Integrable (fun c₁ ↦ ∫ c₂, W (c₁, c₂) ∂connLebMeasure) connLebMeasure := by
    simpa [Real.norm_of_nonneg (hW_nonneg _)] using h_prod.2
  have hω₁_ae : ∀ᵐ c₁ ∂connLebMeasure,
      AEStronglyMeasurable (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂) connLebMeasure :=
    hωg_meas.prodMk_left
  have h_outer_meas : ∀ ε : ℝ, AEStronglyMeasurable
      (fun c₁ ↦ ∫ c₂, ω c c₁ c₂ * diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂ *
        g c₁ * g c₂ ∂connLebMeasure) connLebMeasure := by
    intro ε
    have h_prod_meas : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * diffKernel (fun x ↦ p x + ε * k x) c q.1 q.2 *
          g q.1 * g q.2) (connLebMeasure.prod connLebMeasure) := by
      have h_eq : (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * diffKernel (fun x ↦ p x + ε * k x) c q.1 q.2 *
          g q.1 * g q.2) =
          fun q : ℝ × ℝ ↦ (ω c q.1 q.2 * g q.1 * g q.2) *
            diffKernel (fun x ↦ p x + ε * k x) c q.1 q.2 := by
        ext q; ring
      rw [h_eq]
      have hP_meas : AEStronglyMeasurable (fun x ↦ p x + ε * k x) connLebMeasure :=
        hp_meas.add (hk_meas.const_mul ε)
      have hP1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ p q.1 + ε * k q.1)
          (connLebMeasure.prod connLebMeasure) :=
        hP_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hP2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ p q.2 + ε * k q.2)
          (connLebMeasure.prod connLebMeasure) :=
        hP_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      refine hωg_meas.mul ?_
      unfold diffKernel
      fun_prop
    exact h_prod_meas.integral_prod_right'
  have h_outer_int_0 : Integrable
      (fun c₁ ↦ ∫ c₂, ω c c₁ c₂ * diffKernel (fun x ↦ p x + (0 : ℝ) * k x) c c₁ c₂ *
        g c₁ * g c₂ ∂connLebMeasure) connLebMeasure := by
    refine (hW_outer_int.const_mul (8 * (1 + |p c| + |k c|) ^ 3)).mono' (h_outer_meas 0) ?_
    filter_upwards [h_prod.1] with c₁ hW₁
    calc ‖∫ c₂, ω c c₁ c₂ * diffKernel (fun x ↦ p x + (0 : ℝ) * k x) c c₁ c₂ *
            g c₁ * g c₂ ∂connLebMeasure‖
        ≤ ∫ c₂, ‖ω c c₁ c₂ * diffKernel (fun x ↦ p x + (0 : ℝ) * k x) c c₁ c₂ *
            g c₁ * g c₂‖ ∂connLebMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ c₂, 8 * (1 + |p c| + |k c|) ^ 3 * W (c₁, c₂) ∂connLebMeasure := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hW₁.const_mul _) (Filter.Eventually.of_forall fun c₂ ↦ ?_)
          dsimp only
          have h_eq :
              ω c c₁ c₂ * diffKernel (fun x ↦ p x + (0 : ℝ) * k x) c c₁ c₂ * g c₁ * g c₂ =
              (ω c c₁ c₂ * g c₁ * g c₂) *
                diffKernel (fun x ↦ p x + (0 : ℝ) * k x) c c₁ c₂ := by ring
          rw [h_eq, norm_mul, Real.norm_eq_abs]
          calc |ω c c₁ c₂ * g c₁ * g c₂| *
                ‖diffKernel (fun x ↦ p x + (0 : ℝ) * k x) c c₁ c₂‖
              ≤ |ω c c₁ c₂ * g c₁ * g c₂| *
                  (8 * (1 + |p c| + |k c|) ^ 3 *
                    (1 + |p c₁| + |k c₁|) * (1 + |p c₂| + |k c₂|)) := by
                gcongr; exact norm_diffKernel_le p k (by norm_num : |(0 : ℝ)| < 1) c c₁ c₂
            _ = 8 * (1 + |p c| + |k c|) ^ 3 * W (c₁, c₂) := by dsimp only [W]; ring
      _ = 8 * (1 + |p c| + |k c|) ^ 3 * ∫ c₂, W (c₁, c₂) ∂connLebMeasure := integral_const_mul _ _
  have h_outer_deriv_meas : AEStronglyMeasurable
      (fun c₁ ↦ ∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ *
        diffKernelDeriv (fun x ↦ p x + (0 : ℝ) * k x) k c c₁ c₂ ∂connLebMeasure)
      connLebMeasure := by
    have h_eq0 : (fun x ↦ p x + (0 : ℝ) * k x) = p := by ext x; simp
    rw [h_eq0]
    have h_prod_meas : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2 * diffKernelDeriv p k c q.1 q.2)
        (connLebMeasure.prod connLebMeasure) := by
      have hp1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ p q.1)
          (connLebMeasure.prod connLebMeasure) :=
        hp_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hp2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ p q.2)
          (connLebMeasure.prod connLebMeasure) :=
        hp_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hk1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ k q.1)
          (connLebMeasure.prod connLebMeasure) :=
        hk_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hk2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ k q.2)
          (connLebMeasure.prod connLebMeasure) :=
        hk_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      refine hωg_meas.mul ?_
      convert ((((hp1.mul hk2).add (hp2.mul hk1)).sub
          (aestronglyMeasurable_const (b := 2 * p c * k c))).mul_const (1 - p c)).sub
        (((aestronglyMeasurable_const (b := k c)).mul
          ((hp1.mul hp2).sub (aestronglyMeasurable_const (b := (p c) ^ 2)))).add
          ((aestronglyMeasurable_const (b := k c)).mul
            ((((aestronglyMeasurable_const (b := (1 : ℝ))).sub hp1).mul
              ((aestronglyMeasurable_const (b := (1 : ℝ))).sub hp2)).sub
              (aestronglyMeasurable_const (b := (1 - p c) ^ 2))))) |>.add
        ((aestronglyMeasurable_const (b := p c)).mul
          (((hk1.mul ((aestronglyMeasurable_const (b := (1 : ℝ))).sub hp2)).add
            (((aestronglyMeasurable_const (b := (1 : ℝ))).sub hp1).mul hk2)).sub
            (aestronglyMeasurable_const (b := 2 * (1 - p c) * k c)))) using 1
      ext q
      unfold diffKernelDeriv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    exact h_prod_meas.integral_prod_right'
  have h_outer_bound : ∀ᵐ c₁ ∂connLebMeasure, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ *
        diffKernelDeriv (fun x ↦ p x + ε * k x) k c c₁ c₂ ∂connLebMeasure‖ ≤
      C₀ * ∫ c₂, W (c₁, c₂) ∂connLebMeasure := by
    filter_upwards [h_prod.1] with c₁ hW₁ ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    calc ‖∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ *
            diffKernelDeriv (fun x ↦ p x + ε * k x) k c c₁ c₂ ∂connLebMeasure‖
        ≤ ∫ c₂, ‖ω c c₁ c₂ * g c₁ * g c₂ *
            diffKernelDeriv (fun x ↦ p x + ε * k x) k c c₁ c₂‖ ∂connLebMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ c₂, C₀ * W (c₁, c₂) ∂connLebMeasure := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hW₁.const_mul C₀) (Filter.Eventually.of_forall fun c₂ ↦ ?_)
          dsimp only
          rw [norm_mul, Real.norm_eq_abs]
          calc |ω c c₁ c₂ * g c₁ * g c₂| *
                ‖diffKernelDeriv (fun x ↦ p x + ε * k x) k c c₁ c₂‖
              ≤ |ω c c₁ c₂ * g c₁ * g c₂| *
                  (C₀ * (1 + |p c₁| + |k c₁|) * (1 + |p c₂| + |k c₂|)) := by
                gcongr; exact norm_diffKernelDeriv_le p k hε c c₁ c₂
            _ = C₀ * W (c₁, c₂) := by dsimp only [W]; ring
      _ = C₀ * ∫ c₂, W (c₁, c₂) ∂connLebMeasure := integral_const_mul _ _
  have h_outer_inner_deriv : ∀ᵐ c₁ ∂connLebMeasure, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt
        (fun t ↦ ∫ c₂, ω c c₁ c₂ * diffKernel (fun x ↦ p x + t * k x) c c₁ c₂ *
          g c₁ * g c₂ ∂connLebMeasure)
        (∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ *
          diffKernelDeriv (fun x ↦ p x + ε * k x) k c c₁ c₂ ∂connLebMeasure) ε := by
    filter_upwards [h_prod.1, hω₁_ae] with c₁ hW₁ hω₁ ε hε
    have hε' : |ε| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hε
    have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t c₂ ↦ ω c c₁ c₂ * diffKernel (fun x ↦ p x + t * k x) c c₁ c₂ * g c₁ * g c₂)
      (F' := fun t c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂ *
        diffKernelDeriv (fun x ↦ p x + t * k x) k c c₁ c₂)
      (Metric.ball_mem_nhds ε (sub_pos.mpr (Metric.mem_ball.mp hε)))
      (Filter.Eventually.of_forall fun t ↦
        aestronglyMeasurable_diffKernel_slice hp_meas hk_meas hω₁)
      (integrable_diffKernel_slice hε' hp_meas hk_meas hω₁ hW₁)
      (by
        have hP_meas : AEStronglyMeasurable (fun x ↦ p x + ε * k x) connLebMeasure :=
          hp_meas.add (hk_meas.const_mul ε)
        refine hω₁.mul ?_
        unfold diffKernelDeriv
        fun_prop)
      (by
        refine Filter.Eventually.of_forall fun c₂ t ht ↦ ?_
        have ht0 : |t| < 1 := by
          have ht' : |t - ε| < 1 - |ε| := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
          linarith [abs_sub_abs_le_abs_sub t ε]
        rw [norm_mul, Real.norm_eq_abs]
        calc |ω c c₁ c₂ * g c₁ * g c₂| *
              ‖diffKernelDeriv (fun x ↦ p x + t * k x) k c c₁ c₂‖
            ≤ |ω c c₁ c₂ * g c₁ * g c₂| *
                (C₀ * (1 + |p c₁| + |k c₁|) * (1 + |p c₂| + |k c₂|)) := by
              gcongr; exact norm_diffKernelDeriv_le p k ht0 c c₁ c₂
          _ = C₀ * W (c₁, c₂) := by dsimp only [W]; ring)
      (hW₁.const_mul C₀)
      (Filter.Eventually.of_forall fun c₂ t _ ↦ by
        have h_eq : (fun s ↦ ω c c₁ c₂ * diffKernel (fun x ↦ p x + s * k x) c c₁ c₂ *
            g c₁ * g c₂) =
            fun s ↦ (ω c c₁ c₂ * g c₁ * g c₂) * diffKernel (fun x ↦ p x + s * k x) c c₁ c₂ := by
          ext s; ring
        rw [h_eq]
        exact (hasDerivAt_diffKernel p k c c₁ c₂ t).const_mul _)
    exact h_res.2
  have h_final := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ε c₁ ↦ ∫ c₂, ω c c₁ c₂ * diffKernel (fun x ↦ p x + ε * k x) c c₁ c₂ *
      g c₁ * g c₂ ∂connLebMeasure)
    (F' := fun ε c₁ ↦ ∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ *
      diffKernelDeriv (fun x ↦ p x + ε * k x) k c c₁ c₂ ∂connLebMeasure)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall h_outer_meas)
    h_outer_int_0
    h_outer_deriv_meas
    h_outer_bound
    (hW_outer_int.const_mul C₀)
    h_outer_inner_deriv
  convert h_final.2 using 1
  · ext ε; simp [nonlocalAllenCahnDiff_def, diffKernel, ← connLebMeasure_def]
  · simp [allenCahnDiffDeriv_def, diffKernelDeriv, ← connLebMeasure_def]

/-- Gateaux differentiability of the full right-hand side `allenCahnRhs` at $p$ in direction $k$. -/
theorem hasDerivAt_allenCahnRhs
    {ω : ℝ → ℝ → ℝ → ℝ} {g p k : ℝ → ℝ} {c : ℝ}
    (hp_meas : AEStronglyMeasurable p connLebMeasure)
    (hk_meas : AEStronglyMeasurable k connLebMeasure)
    (hωg_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure))
    (h_dom : Integrable (fun q : ℝ × ℝ ↦
      |ω c q.1 q.2 * g q.1 * g q.2| * (1 + |p q.1| + |k q.1|) * (1 + |p q.2| + |k q.2|))
      (connLebMeasure.prod connLebMeasure)) :
    HasDerivAt (fun ε ↦ allenCahnRhs ω g (fun x ↦ p x + ε * k x) c)
      (allenCahnDiffDeriv ω g p k c +
        ternaryRate ω g c * (-6 * (p c) ^ 2 + 6 * p c - 1) * k c) 0 := by
  have h_diff := hasDerivAt_nonlocalAllenCahnDiff hp_meas hk_meas hωg_meas h_dom
  have hpt : HasDerivAt (fun ε ↦ p c + ε * k c) (k c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k c)).const_add (p c)
  have h1m : HasDerivAt (fun ε ↦ 1 - (p c + ε * k c)) (-k c) 0 := by
    simpa using hpt.const_sub 1
  have h2m : HasDerivAt (fun ε ↦ 2 * (p c + ε * k c) - 1) (2 * k c) 0 := by
    simpa using (hpt.const_mul 2).sub_const 1
  have h_poly : HasDerivAt
      (fun ε ↦ (p c + ε * k c) * (1 - (p c + ε * k c)) * (2 * (p c + ε * k c) - 1))
      ((-6 * (p c) ^ 2 + 6 * p c - 1) * k c) 0 := by
    convert (hpt.mul h1m).mul h2m using 1
    simp only [Pi.mul_apply, zero_mul, add_zero]
    ring
  have h_sum := h_diff.add (h_poly.const_mul (ternaryRate ω g c))
  convert h_sum using 1
  · ext ε; simp [allenCahnRhs_def]
  · ring

/-- Vanishing of $\mathcal{D}'(0) k$ at the polarized equilibrium $\tilde{p}_0 \equiv 0$. -/
theorem allenCahnDiffDeriv_zero (ω : ℝ → ℝ → ℝ → ℝ) (g k : ℝ → ℝ) (c : ℝ) :
    allenCahnDiffDeriv ω g (fun _ ↦ 0) k c = 0 := by
  rw [allenCahnDiffDeriv_def]
  have h_zero : ∀ c₁ c₂ : ℝ,
      ω c c₁ c₂ * g c₁ * g c₂ *
        ((0 * k c₂ + 0 * k c₁ - 2 * 0 * k c) * (1 - 0) -
          k c * (0 * 0 - (0 : ℝ) ^ 2) -
          k c * ((1 - 0) * (1 - 0) - (1 - 0 : ℝ) ^ 2) +
          0 * (k c₁ * (1 - 0) + (1 - 0) * k c₂ - 2 * (1 - 0) * k c)) = 0 := by
    intro c₁ c₂; ring
  simp_rw [h_zero, integral_zero]

/-- Explicit evaluation of the linearized Allen-Cahn operator at $\tilde{p}_0 \equiv 0$:
$\mathcal{D}'(0)k - \Gamma k = -\Gamma k$. -/
theorem allenCahnLinearized_zero (ω : ℝ → ℝ → ℝ → ℝ) (g k : ℝ → ℝ) (c : ℝ) :
    allenCahnDiffDeriv ω g (fun _ ↦ 0) k c +
      ternaryRate ω g c * (-6 * ((fun _ : ℝ ↦ (0 : ℝ)) c) ^ 2 +
        6 * (fun _ : ℝ ↦ (0 : ℝ)) c - 1) * k c =
    -ternaryRate ω g c * k c := by
  rw [allenCahnDiffDeriv_zero]; ring

/-- Vanishing of $\mathcal{D}'(1) k$ at the polarized equilibrium $\tilde{p}_1 \equiv 1$. -/
theorem allenCahnDiffDeriv_one (ω : ℝ → ℝ → ℝ → ℝ) (g k : ℝ → ℝ) (c : ℝ) :
    allenCahnDiffDeriv ω g (fun _ ↦ 1) k c = 0 := by
  rw [allenCahnDiffDeriv_def]
  have h_zero : ∀ c₁ c₂ : ℝ,
      ω c c₁ c₂ * g c₁ * g c₂ *
        ((1 * k c₂ + 1 * k c₁ - 2 * 1 * k c) * (1 - 1) -
          k c * (1 * 1 - (1 : ℝ) ^ 2) -
          k c * ((1 - 1) * (1 - 1) - (1 - 1 : ℝ) ^ 2) +
          1 * (k c₁ * (1 - 1) + (1 - 1) * k c₂ - 2 * (1 - 1) * k c)) = 0 := by
    intro c₁ c₂; ring
  simp_rw [h_zero, integral_zero]

/-- Explicit evaluation of the linearized Allen-Cahn operator at $\tilde{p}_1 \equiv 1$:
$\mathcal{D}'(1)k - \Gamma k = -\Gamma k$. -/
theorem allenCahnLinearized_one (ω : ℝ → ℝ → ℝ → ℝ) (g k : ℝ → ℝ) (c : ℝ) :
    allenCahnDiffDeriv ω g (fun _ ↦ 1) k c +
      ternaryRate ω g c * (-6 * ((fun _ : ℝ ↦ (1 : ℝ)) c) ^ 2 +
        6 * (fun _ : ℝ ↦ (1 : ℝ)) c - 1) * k c =
    -ternaryRate ω g c * k c := by
  rw [allenCahnDiffDeriv_one]; ring

/-- Explicit evaluation of the linearized Allen-Cahn operator at the coexistence state
$\tilde{p}_2 \equiv 1/2$ under `Assumption1 ω`, using symmetry of
$\omega$ in the two influencing agents and Fubini's theorem. -/
theorem allenCahnLinearized_half
    {ω : ℝ → ℝ → ℝ → ℝ} {g k : ℝ → ℝ} {c : ℝ}
    (hω : Assumption1 ω) (hc : c ∈ connDomain)
    (hk_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2 * k q.1)
      (connLebMeasure.prod connLebMeasure))
    (hΓ_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure)) :
    allenCahnDiffDeriv ω g (fun _ ↦ 1 / 2) k c +
      ternaryRate ω g c * (-6 * ((fun _ : ℝ ↦ (1 / 2 : ℝ)) c) ^ 2 +
        6 * (fun _ : ℝ ↦ (1 / 2 : ℝ)) c - 1) * k c =
    (∫ c₁ in connDomain, averagedKernel ω g c c₁ * k c₁ * g c₁) -
      (ternaryRate ω g c / 2) * k c := by
  have : SFinite connLebMeasure := sFinite_connLebMeasure
  have h_ae1 : ∀ᵐ q : ℝ × ℝ ∂(connLebMeasure.prod connLebMeasure), q.1 ∈ connDomain :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_connDomain)
  have h_ae2 : ∀ᵐ q : ℝ × ℝ ∂(connLebMeasure.prod connLebMeasure), q.2 ∈ connDomain :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_connDomain)
  have hk_swap_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2 * k q.2)
      (connLebMeasure.prod connLebMeasure) := by
    refine hk_int.swap.congr ?_
    filter_upwards [h_ae1, h_ae2] with q hq1 hq2
    dsimp only [Function.comp_def, Prod.swap]
    rw [hω.symm c hc q.2 hq2 q.1 hq1]
    ring
  have h_fubini :
      (∫ c₁ in connDomain, ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ * k c₂) =
        ∫ c₁ in connDomain, ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ * k c₁ := by
    rw [← connLebMeasure_def, integral_integral_swap hk_swap_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_connDomain] with c₂ hc₂
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_connDomain] with c₁ hc₁
    rw [hω.symm c hc c₁ hc₁ c₂ hc₂]
    ring
  have hk_prod := (integrable_prod_iff hk_int.aestronglyMeasurable).mp hk_int
  have hk2_prod := (integrable_prod_iff hk_swap_int.aestronglyMeasurable).mp hk_swap_int
  have hΓ_prod := (integrable_prod_iff hΓ_int.aestronglyMeasurable).mp hΓ_int
  have h_diff_half :
      allenCahnDiffDeriv ω g (fun _ ↦ 1 / 2) k c =
        (∫ c₁ in connDomain, averagedKernel ω g c c₁ * k c₁ * g c₁) -
          ternaryRate ω g c * k c := by
    rw [allenCahnDiffDeriv_def]
    have h_split_pt : ∀ c₁ c₂ : ℝ,
        ω c c₁ c₂ * g c₁ * g c₂ *
          ((1 / 2 * k c₂ + 1 / 2 * k c₁ - 2 * (1 / 2) * k c) * (1 - 1 / 2) -
            k c * (1 / 2 * (1 / 2) - (1 / 2 : ℝ) ^ 2) -
            k c * ((1 - 1 / 2) * (1 - 1 / 2) - (1 - 1 / 2 : ℝ) ^ 2) +
            1 / 2 * (k c₁ * (1 - 1 / 2) + (1 - 1 / 2) * k c₂ - 2 * (1 - 1 / 2) * k c)) =
        ((1 / 2) * (ω c c₁ c₂ * g c₁ * g c₂ * k c₁) +
          (1 / 2) * (ω c c₁ c₂ * g c₁ * g c₂ * k c₂)) -
        (ω c c₁ c₂ * g c₁ * g c₂) * k c := by
      intro c₁ c₂; ring
    simp_rw [h_split_pt, ← connLebMeasure_def]
    have h_inner : ∀ᵐ c₁ ∂connLebMeasure,
        (∫ c₂, ((1 / 2) * (ω c c₁ c₂ * g c₁ * g c₂ * k c₁) +
            (1 / 2) * (ω c c₁ c₂ * g c₁ * g c₂ * k c₂)) -
          (ω c c₁ c₂ * g c₁ * g c₂) * k c ∂connLebMeasure) =
        ((1 / 2) * ∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ * k c₁ ∂connLebMeasure) +
          ((1 / 2) * ∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ * k c₂ ∂connLebMeasure) -
        (∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ ∂connLebMeasure) * k c := by
      filter_upwards [hk_prod.1, hk2_prod.1, hΓ_prod.1] with c₁ h1 h2 h3
      have hsub := integral_sub ((h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ)))
        (h3.mul_const (k c))
      simp only [Pi.add_apply] at hsub
      have hadd := integral_add (h1.const_mul (1 / 2 : ℝ)) (h2.const_mul (1 / 2 : ℝ))
      rw [hsub, hadd, integral_const_mul, integral_const_mul,
        integral_mul_const, integral_mul_const]
    have h_sum1 : Integrable
        (fun c₁ ↦ (1 / 2) * ∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ * k c₁ ∂connLebMeasure)
        connLebMeasure := hk_int.integral_prod_left.const_mul (1 / 2)
    have h_sum2 : Integrable
        (fun c₁ ↦ (1 / 2) * ∫ c₂, ω c c₁ c₂ * g c₁ * g c₂ * k c₂ ∂connLebMeasure)
        connLebMeasure := hk_swap_int.integral_prod_left.const_mul (1 / 2)
    have hsub_out := integral_sub (h_sum1.add h_sum2) (hΓ_int.integral_prod_left.mul_const (k c))
    simp only [Pi.add_apply] at hsub_out
    have hadd_out := integral_add h_sum1 h_sum2
    rw [integral_congr_ae h_inner, hsub_out, hadd_out,
      integral_const_mul, integral_const_mul, integral_mul_const,
      connLebMeasure_def, h_fubini, ← two_mul, ← mul_assoc]
    norm_num
    rw [ternaryRate_def]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun c₁ ↦ ?_)
    dsimp only
    rw [averagedKernel_def]
    have h_eq : (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂ * k c₁) =
        fun c₂ ↦ (ω c c₁ c₂ * g c₂) * (k c₁ * g c₁) := by
      ext c₂; ring
    rw [h_eq, integral_mul_const]
    ring
  rw [h_diff_half]
  ring

/-- Equivalence between the linearized eigenvalue problem at $\tilde{p}_2 \equiv 1/2$ and the
resolvent integral equation
whenever $\lambda + \Gamma(c)/2 \ne 0$. -/
theorem allenCahnLinearized_half_eigenvalue_iff
    {ω : ℝ → ℝ → ℝ → ℝ} {g k : ℝ → ℝ} {lam c : ℝ}
    (hω : Assumption1 ω) (hc : c ∈ connDomain)
    (hk_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2 * k q.1)
      (connLebMeasure.prod connLebMeasure))
    (hΓ_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure))
    (hdenom : lam + ternaryRate ω g c / 2 ≠ 0) :
    allenCahnDiffDeriv ω g (fun _ ↦ 1 / 2) k c +
      ternaryRate ω g c * (-6 * ((fun _ : ℝ ↦ (1 / 2 : ℝ)) c) ^ 2 +
        6 * (fun _ : ℝ ↦ (1 / 2 : ℝ)) c - 1) * k c = lam * k c ↔
    k c = ∫ c₁ in connDomain, resolventKernel ω g lam c c₁ * k c₁ * g c₁ := by
  rw [allenCahnLinearized_half hω hc hk_int hΓ_int]
  have h_res_int :
      (∫ c₁ in connDomain, resolventKernel ω g lam c c₁ * k c₁ * g c₁) =
        (∫ c₁ in connDomain, averagedKernel ω g c c₁ * k c₁ * g c₁) /
          (lam + ternaryRate ω g c / 2) := by
    rw [← integral_div]
    congr 1 with c₁
    rw [resolventKernel_def]
    ring
  rw [h_res_int, eq_div_iff hdenom]
  constructor
  · intro h; linarith
  · intro h; linarith

/-! ### 4. Positivity, $L^\infty$ Regularity, and Non-Existence of Negative Eigenvalues -/

private lemma setIntegral_mul_density_pos {a g : ℝ → ℝ}
    (hg : IsConnectivityDensity g)
    (ha_pos : ∀ c ∈ connDomain, 0 < a c)
    (hint : IntegrableOn (fun c ↦ a c * g c) connDomain volume) :
    0 < ∫ c in connDomain, a c * g c := by
  have hnn : ∀ c ∈ connDomain, 0 ≤ a c * g c := fun c hc ↦
    mul_nonneg (le_of_lt (ha_pos c hc)) (hg.nonneg c hc)
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_connDomain hnn) fun heq ↦ ?_
  have heq' : ∫ c, a c * g c ∂connLebMeasure = 0 := by
    rw [connLebMeasure_def]
    exact heq.symm
  have hnn' : ∀ᵐ c ∂connLebMeasure, 0 ≤ a c * g c := by
    rw [connLebMeasure_def]; exact ae_restrict_of_forall_mem measurableSet_connDomain hnn
  have hint' : Integrable (fun c ↦ a c * g c) connLebMeasure := by
    rw [connLebMeasure_def]; exact hint
  rw [integral_eq_zero_iff_of_nonneg_ae hnn' hint'] at heq'
  have hg_zero : ∀ᵐ c ∂connLebMeasure, g c = 0 := by
    filter_upwards [heq', ae_restrict_mem measurableSet_connDomain] with c hmul hc
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (ha_pos c hc))
  have h_one := hg.integral_eq_one
  rw [← connLebMeasure_def, integral_eq_zero_of_ae hg_zero] at h_one
  norm_num at h_one

/-- Nonnegativity of the marginalized kernel $G(c, c_\ast) \ge 0$ under `Assumption1 ω` and
`IsConnectivityDensity g`. -/
theorem averagedKernel_nonneg {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hω : Assumption1 ω)
    {c c₁ : ℝ} (hc : c ∈ connDomain) (hc₁ : c₁ ∈ connDomain) :
    0 ≤ averagedKernel ω g c c₁ := by
  rw [averagedKernel_def]
  refine setIntegral_nonneg measurableSet_connDomain fun c₂ hc₂ ↦ ?_
  exact mul_nonneg (le_of_lt (hω.pos c hc c₁ hc₁ c₂ hc₂)) (hg.nonneg c₂ hc₂)

/-- Strict positivity $G(c, c_\ast) > 0$ on $\mathbb{R}_+^2$ when $c_{**} \mapsto \omega(c, c_\ast,
c_{**}) g(c_{**})$ is integrable on $\mathbb{R}_+$. -/
theorem averagedKernel_pos {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hω : Assumption1 ω)
    {c c₁ : ℝ} (hc : c ∈ connDomain) (hc₁ : c₁ ∈ connDomain)
    (hint : IntegrableOn (fun c₂ ↦ ω c c₁ c₂ * g c₂) connDomain volume) :
    0 < averagedKernel ω g c c₁ := by
  rw [averagedKernel_def]
  exact setIntegral_mul_density_pos hg (fun c₂ hc₂ ↦ hω.pos c hc c₁ hc₁ c₂ hc₂) hint

/-- Identity $\Gamma(c) = \int_{\mathbb{R}_+} G(c, c_\ast) g(c_\ast)\,\mathrm{d}c_\ast$. -/
theorem ternaryRate_eq_integral_averagedKernel (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    ternaryRate ω g c = ∫ c₁ in connDomain, averagedKernel ω g c c₁ * g c₁ := by
  rw [ternaryRate_def]
  congr 1 with c₁
  rw [averagedKernel_def, ← integral_mul_const]
  congr 1 with c₂
  ring

/-- Nonnegativity $\Gamma(c) \ge 0$ on $\mathbb{R}_+$ under `Assumption1 ω` and
`IsConnectivityDensity g`. -/
theorem ternaryRate_nonneg {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hω : Assumption1 ω)
    {c : ℝ} (hc : c ∈ connDomain) :
    0 ≤ ternaryRate ω g c := by
  rw [ternaryRate_eq_integral_averagedKernel]
  refine setIntegral_nonneg measurableSet_connDomain fun c₁ hc₁ ↦ ?_
  exact mul_nonneg (averagedKernel_nonneg hg hω hc hc₁) (hg.nonneg c₁ hc₁)

/-- Strict positivity $\Gamma(c) > 0$ on $\mathbb{R}_+$. -/
theorem ternaryRate_pos {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hω : Assumption1 ω)
    {c : ℝ} (hc : c ∈ connDomain)
    (hint_inner : ∀ c₁ ∈ connDomain, IntegrableOn (fun c₂ ↦ ω c c₁ c₂ * g c₂) connDomain volume)
    (hint_outer : IntegrableOn (fun c₁ ↦ averagedKernel ω g c c₁ * g c₁) connDomain volume) :
    0 < ternaryRate ω g c := by
  rw [ternaryRate_eq_integral_averagedKernel]
  exact setIntegral_mul_density_pos hg
    (fun c₁ hc₁ ↦ averagedKernel_pos hg hω hc hc₁ (hint_inner c₁ hc₁)) hint_outer

/-- Positivity of the resolvent kernel $G_\lambda(c, c_\ast) > 0$ when $G(c, c_\ast) > 0$ and
$\lambda + \Gamma(c)/2 > 0$. -/
theorem resolventKernel_pos {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {lam c c₁ : ℝ}
    (hG : 0 < averagedKernel ω g c c₁) (hdenom : 0 < lam + ternaryRate ω g c / 2) :
    0 < resolventKernel ω g lam c c₁ :=
  div_pos hG hdenom

private lemma integral_connMeasure_eq_setIntegral {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g) (f : ℝ → ℝ) :
    (∫ x, f x ∂connMeasure g) = ∫ x in connDomain, f x * g x := by
  rw [connMeasure_def, integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← connLebMeasure_def]
  refine setIntegral_congr_fun measurableSet_connDomain fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hg.nonneg x hx), smul_eq_mul, mul_comm]

private lemma eLpNorm_top_lt_top_of_ae_norm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f ⊤ μ < ⊤ := by
  rw [eLpNorm_exponent_top hf]
  refine (essSup_le_of_ae_le (ENNReal.ofReal C) ?_).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hC] with x hx
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hx

private lemma averagedKernel_measurable {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g)
    (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2)) :
    Measurable (Function.uncurry (averagedKernel ω g)) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have h_eq : Function.uncurry (averagedKernel ω g) =
      fun p : ℝ × ℝ ↦ ∫ c₂, ω p.1 p.2 c₂ ∂connMeasure g := by
    ext ⟨c, c₁⟩
    exact (integral_connMeasure_eq_setIntegral hg hg_meas (fun c₂ ↦ ω c c₁ c₂)).symm
  rw [h_eq]
  have h_assoc : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ω q.1.1 q.1.2 q.2) :=
    hω_meas.comp MeasurableEquiv.prodAssoc.measurable
  exact h_assoc.stronglyMeasurable.integral_prod_right'.measurable

private lemma averagedKernel_ae_le_essSup {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g) (hω : Assumption2 ω g)
    (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2)) :
    ∀ᵐ p : ℝ × ℝ ∂((connMeasure g).prod (connMeasure g)),
      ‖averagedKernel ω g p.1 p.2‖ ≤
        (eLpNorm (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) ⊤
          ((connMeasure g).prod ((connMeasure g).prod (connMeasure g)))).toReal := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  set M := eLpNorm (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) ⊤
    ((connMeasure g).prod ((connMeasure g).prod (connMeasure g)))
  have hM_lt : M < ⊤ := hω.mem_Linf
  have h_ae3 : ∀ᵐ q : ℝ × ℝ × ℝ ∂((connMeasure g).prod ((connMeasure g).prod (connMeasure g))),
      ‖ω q.1 q.2.1 q.2.2‖ ≤ M.toReal := by
    have h_ess : ∀ᵐ q : ℝ × ℝ × ℝ ∂((connMeasure g).prod ((connMeasure g).prod (connMeasure g))),
        ‖ω q.1 q.2.1 q.2.2‖ₑ ≤ M := by
      have h1 := ae_le_eLpNormEssSup (f := fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2)
        (μ := (connMeasure g).prod ((connMeasure g).prod (connMeasure g)))
      rwa [← eLpNorm_exponent_top hω_meas.aestronglyMeasurable] at h1
    filter_upwards [h_ess] with q hq
    rw [Real.eNorm_eq_ofReal_abs] at hq
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hM_lt)).mp hq
  have h_ae_iter : ∀ᵐ c ∂connMeasure g, ∀ᵐ c₁ ∂connMeasure g, ∀ᵐ c₂ ∂connMeasure g,
      ‖ω c c₁ c₂‖ ≤ M.toReal := by
    filter_upwards [Measure.ae_ae_of_ae_prod h_ae3] with c hc
    exact Measure.ae_ae_of_ae_prod hc
  have hG_meas := averagedKernel_measurable hg hg_meas hω_meas
  change ∀ᵐ p : ℝ × ℝ ∂((connMeasure g).prod (connMeasure g)),
    ‖Function.uncurry (averagedKernel ω g) p‖ ≤ M.toReal
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hG_meas.norm measurable_const)]
  filter_upwards [h_ae_iter] with c hc
  filter_upwards [hc] with c₁ hc₁
  dsimp only [Function.uncurry]
  rw [averagedKernel_def, ← integral_connMeasure_eq_setIntegral hg hg_meas (fun c₂ ↦ ω c c₁ c₂)]
  simpa using norm_integral_le_of_norm_le_const hc₁

/-- Essential boundedness $G \in L^\infty(\mathbb{R}_+ \times \mathbb{R}_+, \mu \times \mu)$
under `Assumption2 ω g`. -/
theorem averagedKernel_eLpNorm_top_lt_top {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g) (hω : Assumption2 ω g)
    (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2)) :
    eLpNorm (Function.uncurry (averagedKernel ω g)) ⊤
      ((connMeasure g).prod (connMeasure g)) < ⊤ :=
  eLpNorm_top_lt_top_of_ae_norm_le
    (averagedKernel_measurable hg hg_meas hω_meas).aestronglyMeasurable
    _ (averagedKernel_ae_le_essSup hg hg_meas hω hω_meas)

/-- Essential boundedness $\Gamma \in L^\infty(\mathbb{R}_+, \mu)$ under
`Assumption2 ω g`. -/
theorem ternaryRate_eLpNorm_top_lt_top {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g) (hω : Assumption2 ω g)
    (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2)) :
    eLpNorm (ternaryRate ω g) ⊤ (connMeasure g) < ⊤ := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hG_meas := averagedKernel_measurable hg hg_meas hω_meas
  have hΓ_meas : Measurable (ternaryRate ω g) := by
    have h_eq : ternaryRate ω g = fun c ↦ ∫ c₁, Function.uncurry (averagedKernel ω g) (c, c₁)
        ∂connMeasure g := by
      ext c
      rw [ternaryRate_eq_integral_averagedKernel,
        ← integral_connMeasure_eq_setIntegral hg hg_meas (averagedKernel ω g c)]
      rfl
    rw [h_eq]
    exact hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  have h_ae_prod := averagedKernel_ae_le_essSup hg hg_meas hω hω_meas
  refine eLpNorm_top_lt_top_of_ae_norm_le hΓ_meas.aestronglyMeasurable
    ((eLpNorm (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) ⊤
      ((connMeasure g).prod ((connMeasure g).prod (connMeasure g)))).toReal) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h_ae_prod] with c hc
  rw [ternaryRate_eq_integral_averagedKernel,
    ← integral_connMeasure_eq_setIntegral hg hg_meas (averagedKernel ω g c)]
  simpa using norm_integral_le_of_norm_le_const hc

/-- Essential boundedness $G_\lambda \in L^\infty(\mathbb{R}_+ \times \mathbb{R}_+, \mu \times
\mu)$ for $\lambda > 0$ under `Assumption2 ω g`. -/
theorem resolventKernel_eLpNorm_top_lt_top {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {lam : ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g) (hω : Assumption2 ω g)
    (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2))
    (hlam : 0 < lam) :
    eLpNorm (Function.uncurry (resolventKernel ω g lam)) ⊤
      ((connMeasure g).prod (connMeasure g)) < ⊤ := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hG_meas := averagedKernel_measurable hg hg_meas hω_meas
  have hΓ_meas : Measurable (ternaryRate ω g) := by
    have h_eq : ternaryRate ω g = fun c ↦ ∫ c₁, Function.uncurry (averagedKernel ω g) (c, c₁)
        ∂connMeasure g := by
      ext c
      rw [ternaryRate_eq_integral_averagedKernel,
        ← integral_connMeasure_eq_setIntegral hg hg_meas (averagedKernel ω g c)]
      rfl
    rw [h_eq]
    exact hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hGl_meas : Measurable (Function.uncurry (resolventKernel ω g lam)) :=
    hG_meas.div (measurable_const.add ((hΓ_meas.comp measurable_fst).div_const 2))
  have h_ae_G := averagedKernel_ae_le_essSup hg hg_meas hω hω_meas
  have h_conn_c : ∀ᵐ p : ℝ × ℝ ∂((connMeasure g).prod (connMeasure g)), p.1 ∈ connDomain := by
    refine Measure.quasiMeasurePreserving_fst.ae ?_
    rw [connMeasure_def, ae_withDensity_iff hg_meas.ennreal_ofReal]
    filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc _
    exact hc
  set C := (eLpNorm (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) ⊤
    ((connMeasure g).prod ((connMeasure g).prod (connMeasure g)))).toReal / lam
  refine eLpNorm_top_lt_top_of_ae_norm_le hGl_meas.aestronglyMeasurable C ?_
  filter_upwards [h_ae_G, h_conn_c] with p hp hc
  dsimp only [Function.uncurry]
  rw [resolventKernel_def]
  have hΓ : 0 ≤ ternaryRate ω g p.1 := ternaryRate_nonneg hg hω.toAssumption1 hc
  have hdenom_ge : lam ≤ lam + ternaryRate ω g p.1 / 2 := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hlam hdenom_ge)]
  rw [Real.norm_eq_abs] at hp
  calc |averagedKernel ω g p.1 p.2| / (lam + ternaryRate ω g p.1 / 2)
      ≤ |averagedKernel ω g p.1 p.2| / lam :=
        div_le_div_of_nonneg_left (abs_nonneg _) hlam hdenom_ge
    _ ≤ C := div_le_div_of_nonneg_right hp (le_of_lt hlam)

/-- Equation `\label{eq:lambda_norm}` admits no solution with $\lambda < 0$ whenever
$\Gamma(c) > 0$ and $\lambda + \Gamma(c)/2 > 0$ on $\mathbb{R}_+$. -/
theorem no_neg_eigenvalue_const_perturbation
    {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {lam : ℝ}
    (hg : IsConnectivityDensity g)
    (hlam : lam < 0)
    (hΓ_pos : ∀ c ∈ connDomain, 0 < ternaryRate ω g c)
    (hdenom_pos : ∀ c ∈ connDomain, 0 < lam + ternaryRate ω g c / 2) :
    ∫ c in connDomain,
      (ternaryRate ω g c / (lam + ternaryRate ω g c / 2)) * g c ≠ 1 := by
  by_cases hint : IntegrableOn
      (fun c ↦ (ternaryRate ω g c / (lam + ternaryRate ω g c / 2)) * g c) connDomain volume
  · intro heq
    have h_ratio_gt : ∀ c ∈ connDomain, 1 < ternaryRate ω g c / (lam + ternaryRate ω g c / 2) := by
      intro c hc
      exact (one_lt_div (hdenom_pos c hc)).mpr (by linarith [hΓ_pos c hc])
    have h_diff_eq : (fun c ↦ (ternaryRate ω g c / (lam + ternaryRate ω g c / 2) - 1) * g c) =
        fun c ↦ (ternaryRate ω g c / (lam + ternaryRate ω g c / 2)) * g c - g c := by
      ext c; ring
    have h_diff_pos : 0 < ∫ c in connDomain,
        (ternaryRate ω g c / (lam + ternaryRate ω g c / 2) - 1) * g c :=
      setIntegral_mul_density_pos hg (fun c hc ↦ sub_pos.mpr (h_ratio_gt c hc))
        (by rw [h_diff_eq]; exact hint.sub hg.integrable)
    rw [h_diff_eq, integral_sub hint hg.integrable, heq, hg.integral_eq_one, sub_self] at h_diff_pos
    exact lt_irrefl 0 h_diff_pos
  · rw [integral_undef hint]
    norm_num

end Papers.arxiv_2407_03375
