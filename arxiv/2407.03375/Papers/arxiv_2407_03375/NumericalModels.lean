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

public import Papers.arxiv_2407_03375.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Schemes, Benchmark Models, and Equilibrium Evaluations

Formalization of Section 5 (numerical discretization and analytical benchmark evaluations) and
the spectral-gap counterexample for the Appendix Poincare argument in Burger, Loy, and Rossi,
*"Asymptotic and stability analysis of kinetic models for opinion formation on networks: an
Allen-Cahn approach"* (`arXiv:2407.03375v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_03375.semiImplicitGain`, `Papers.arxiv_2407_03375.semiImplicitLoss`,
  `Papers.arxiv_2407_03375.semiImplicitStep`: Section 5.1 explicit-implicit time-stepping
  scheme, $[0, 1]$-invariance, exact fixed points ($0$, $1$, $1/2$), and monotonicity in $p$.
* `Papers.arxiv_2407_03375.g₁`, `Papers.arxiv_2407_03375.ω₁`,
  `Papers.arxiv_2407_03375.g₂`, `Papers.arxiv_2407_03375.ω₂`,
  `Papers.arxiv_2407_03375.ω₂Indicator`, `Papers.arxiv_2407_03375.g₃`: Section 5.2
  benchmark connectivity densities and interaction kernels satisfying Assumptions 1 and 2.
* `Papers.arxiv_2407_03375.gExp`, `Papers.arxiv_2407_03375.bProd`,
  `Papers.arxiv_2407_03375.bInfluencer`, `Papers.arxiv_2407_03375.kCont`,
  `Papers.arxiv_2407_03375.gFatTail`: Sections 5.3--5.4 exponential and fat-tailed
  connectivity densities, adjoint eigenfunctions, and exact asymptotic equilibrium moments.
* `Papers.arxiv_2407_03375.bDecay`, `Papers.arxiv_2407_03375.erratumTestFn`,
  `Papers.arxiv_2407_03375.counterexample_lemma1_without_poincare`: compiling counterexample
  showing that Assumption 3 and eigenfunction normalization alone do not imply a positive
  Poincare constant $\nu_3 > 0$ when $\inf_c B(c, c_*) = 0$.

## Source correspondence

* Compiled `main.tex` (`arXiv:2407.03375v1`):
  - Section 5.1 (`\subsection{Numerical scheme}`, lines 817--836): `semiImplicitGain`,
    `semiImplicitLoss`, `semiImplicitStep`, `semiImplicitStep_mem_Icc`,
    `semiImplicitStep_zero`, `semiImplicitStep_one`, `semiImplicitStep_half`,
    `semiImplicitStep_mono`.
  - Section 5.2 (`\subsection{Two-against one model}`, lines 837--864): `g₁`, `ω₁`,
    `g₂`, `ω₂`, `ω₂Indicator`, `g₃`.
  - Section 5.3 (`\subsection{Ochrombel simplified model}`, lines 867--881): `gExp`,
    `bProd`, `bInfluencer`, and asymptotic equilibrium integrals.
  - Section 5.4 (`\subsection{Continuous opinion model}`, lines 884--898): `kCont`,
    `gFatTail`, normalized adjoint eigenfunction $m^{BK}(c) = c$, and $\rho_w = 1/4$.
  - Section 7 (`\section{Appendix}`, lines 955--974): `bDecay`,
    `erratumTestFn`, `counterexample_lemma1_without_poincare`.
-/

@[expose] public section

namespace Papers.arxiv_2407_03375

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### 1. Section 5.1: Explicit-Implicit Numerical Scheme -/

/-- Gain integral $A^n(c) := \int_{\mathbb{R}_+^2} \omega(c, c_*, c_{**}) g(c_*) g(c_{**})
p(c_*) p(c_{**})\,\mathrm{d}c_*\,\mathrm{d}c_{**}$ in the explicit-implicit scheme. -/
noncomputable def semiImplicitGain (ω : ℝ → ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ * p c₁ * p c₂

/-- Unfolding lemma for `semiImplicitGain`. -/
lemma semiImplicitGain_def (ω : ℝ → ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) :
    semiImplicitGain ω g p c =
      ∫ c₁ in connDomain, ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ * p c₁ * p c₂ := rfl

/-- Loss integral $B^n(c) := \int_{\mathbb{R}_+^2} \omega(c, c_*, c_{**}) g(c_*) g(c_{**})
(1 - p(c_*))(1 - p(c_{**}))\,\mathrm{d}c_*\,\mathrm{d}c_{**}$ in the explicit-implicit scheme. -/
noncomputable def semiImplicitLoss (ω : ℝ → ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, ∫ c₂ in connDomain,
    ω c c₁ c₂ * g c₁ * g c₂ * (1 - p c₁) * (1 - p c₂)

/-- Unfolding lemma for `semiImplicitLoss`. -/
lemma semiImplicitLoss_def (ω : ℝ → ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (c : ℝ) :
    semiImplicitLoss ω g p c =
      ∫ c₁ in connDomain, ∫ c₂ in connDomain,
        ω c c₁ c₂ * g c₁ * g c₂ * (1 - p c₁) * (1 - p c₂) := rfl

/-- One time step $p^{n+1}(c) := \frac{p^n(c) + \Delta t\,A^n(c)}{1 + \Delta t(A^n(c) + B^n(c))}$
of the explicit-implicit discretization for the nonlocal Allen-Cahn equation. -/
noncomputable def semiImplicitStep (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (dt : ℝ) (p : ℝ → ℝ)
    (c : ℝ) : ℝ :=
  (p c + dt * semiImplicitGain ω g p c) /
    (1 + dt * (semiImplicitGain ω g p c + semiImplicitLoss ω g p c))

/-- Unfolding lemma for `semiImplicitStep`. -/
lemma semiImplicitStep_def (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (dt : ℝ) (p : ℝ → ℝ) (c : ℝ) :
    semiImplicitStep ω g dt p c =
      (p c + dt * semiImplicitGain ω g p c) /
        (1 + dt * (semiImplicitGain ω g p c + semiImplicitLoss ω g p c)) := rfl

/-- Equivalence between `semiImplicitStep` and the implicit linear-in-$p^{n+1}$ difference
formulation $(p^{n+1}(c) - p^n(c)) / \Delta t = (1 - p^{n+1}(c))A^n(c) - p^{n+1}(c)B^n(c)$. -/
theorem semiImplicitStep_eq_implicit_form {ω : ℝ → ℝ → ℝ → ℝ} {g p : ℝ → ℝ} {dt c : ℝ}
    (hdt : dt ≠ 0)
    (hden : 1 + dt * (semiImplicitGain ω g p c + semiImplicitLoss ω g p c) ≠ 0) :
    (semiImplicitStep ω g dt p c - p c) / dt =
      (1 - semiImplicitStep ω g dt p c) * semiImplicitGain ω g p c -
        semiImplicitStep ω g dt p c * semiImplicitLoss ω g p c := by
  rw [semiImplicitStep_def]
  field_simp [hdt, hden]
  ring

/-- Nonnegativity of `semiImplicitGain` when $\omega \ge 0$, $g \ge 0$, and $p \ge 0$ on
$\mathbb{R}_+$. -/
lemma semiImplicitGain_nonneg {ω : ℝ → ℝ → ℝ → ℝ} {g p : ℝ → ℝ}
    (hω : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, ∀ c₂ ∈ connDomain, 0 ≤ ω c c₁ c₂)
    (hg : ∀ c ∈ connDomain, 0 ≤ g c) (hp : ∀ c ∈ connDomain, 0 ≤ p c)
    {c : ℝ} (hc : c ∈ connDomain) :
    0 ≤ semiImplicitGain ω g p c := by
  rw [semiImplicitGain_def]
  refine setIntegral_nonneg measurableSet_connDomain fun c₁ hc₁ ↦ ?_
  refine setIntegral_nonneg measurableSet_connDomain fun c₂ hc₂ ↦ ?_
  have h1 := hω c hc c₁ hc₁ c₂ hc₂
  have h2 := hg c₁ hc₁
  have h3 := hg c₂ hc₂
  have h4 := hp c₁ hc₁
  have h5 := hp c₂ hc₂
  positivity

/-- Nonnegativity of `semiImplicitLoss` when $\omega \ge 0$, $g \ge 0$, and $p \le 1$ on
$\mathbb{R}_+$. -/
lemma semiImplicitLoss_nonneg {ω : ℝ → ℝ → ℝ → ℝ} {g p : ℝ → ℝ}
    (hω : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, ∀ c₂ ∈ connDomain, 0 ≤ ω c c₁ c₂)
    (hg : ∀ c ∈ connDomain, 0 ≤ g c) (hp : ∀ c ∈ connDomain, p c ≤ 1)
    {c : ℝ} (hc : c ∈ connDomain) :
    0 ≤ semiImplicitLoss ω g p c := by
  rw [semiImplicitLoss_def]
  refine setIntegral_nonneg measurableSet_connDomain fun c₁ hc₁ ↦ ?_
  refine setIntegral_nonneg measurableSet_connDomain fun c₂ hc₂ ↦ ?_
  have h1 := hω c hc c₁ hc₁ c₂ hc₂
  have h2 := hg c₁ hc₁
  have h3 := hg c₂ hc₂
  have h4 : 0 ≤ 1 - p c₁ := sub_nonneg.mpr (hp c₁ hc₁)
  have h5 : 0 ≤ 1 - p c₂ := sub_nonneg.mpr (hp c₂ hc₂)
  positivity

/-- Pointwise $[0, 1]$-invariance of `semiImplicitStep` given nonnegativity of the gain and loss
integrals at $c$. -/
theorem semiImplicitStep_mem_Icc_of_nonneg {ω : ℝ → ℝ → ℝ → ℝ} {g p : ℝ → ℝ} {dt c : ℝ}
    (hA : 0 ≤ semiImplicitGain ω g p c) (hB : 0 ≤ semiImplicitLoss ω g p c)
    (hp0 : 0 ≤ p c) (hp1 : p c ≤ 1) (hdt : 0 < dt) :
    0 ≤ semiImplicitStep ω g dt p c ∧ semiImplicitStep ω g dt p c ≤ 1 := by
  rw [semiImplicitStep_def]
  have hden : 0 < 1 + dt * (semiImplicitGain ω g p c + semiImplicitLoss ω g p c) := by
    nlinarith
  refine ⟨div_nonneg (by nlinarith) hden.le, (div_le_one hden).mpr ?_⟩
  nlinarith

/-- Invariance of the physical range $[0, 1]$ under one step of `semiImplicitStep` for any
positive kernel $\omega$, connectivity density $g$, and time step $\Delta t > 0$. -/
theorem semiImplicitStep_mem_Icc {ω : ℝ → ℝ → ℝ → ℝ} {g p : ℝ → ℝ} {dt c : ℝ}
    (hω : Assumption1 ω) (hg : IsConnectivityDensity g)
    (hp : ∀ x ∈ connDomain, 0 ≤ p x ∧ p x ≤ 1) (hdt : 0 < dt) (hc : c ∈ connDomain) :
    0 ≤ semiImplicitStep ω g dt p c ∧ semiImplicitStep ω g dt p c ≤ 1 :=
  semiImplicitStep_mem_Icc_of_nonneg
    (semiImplicitGain_nonneg (fun a ha b hb d hd ↦ (hω.pos a ha b hb d hd).le)
      hg.nonneg (fun x hx ↦ (hp x hx).1) hc)
    (semiImplicitLoss_nonneg (fun a ha b hb d hd ↦ (hω.pos a ha b hb d hd).le)
      hg.nonneg (fun x hx ↦ (hp x hx).2) hc)
    (hp c hc).1 (hp c hc).2 hdt

/-- The polarized state $p \equiv 0$ is an exact fixed point of `semiImplicitStep`. -/
theorem semiImplicitStep_zero (ω : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (dt c : ℝ) :
    semiImplicitStep ω g dt (fun _ ↦ 0) c = 0 := by
  have hgain : semiImplicitGain ω g (fun _ ↦ 0) c = 0 := by
    simp [semiImplicitGain_def]
  rw [semiImplicitStep_def, hgain]
  simp

/-- The polarized state $p \equiv 1$ is an exact fixed point of `semiImplicitStep`. -/
theorem semiImplicitStep_one {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {dt c : ℝ}
    (hω : Assumption1 ω) (hg : IsConnectivityDensity g) (hdt : 0 ≤ dt) (hc : c ∈ connDomain) :
    semiImplicitStep ω g dt (fun _ ↦ 1) c = 1 := by
  have hloss : semiImplicitLoss ω g (fun _ ↦ 1) c = 0 := by
    simp [semiImplicitLoss_def]
  have hgain : 0 ≤ semiImplicitGain ω g (fun _ ↦ 1) c :=
    semiImplicitGain_nonneg (fun a ha b hb d hd ↦ (hω.pos a ha b hb d hd).le)
      hg.nonneg (fun _ _ ↦ zero_le_one) hc
  have hden : 1 + dt * semiImplicitGain ω g (fun _ ↦ 1) c ≠ 0 := by nlinarith
  rw [semiImplicitStep_def, hloss, add_zero]
  exact div_self hden

/-- The coexistence state $p \equiv 1/2$ is an exact fixed point of `semiImplicitStep`. -/
theorem semiImplicitStep_half {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {dt c : ℝ}
    (hω : Assumption1 ω) (hg : IsConnectivityDensity g) (hdt : 0 ≤ dt) (hc : c ∈ connDomain) :
    semiImplicitStep ω g dt (fun _ ↦ (1 / 2 : ℝ)) c = 1 / 2 := by
  have hgain_loss :
      semiImplicitLoss ω g (fun _ ↦ (1 / 2 : ℝ)) c =
        semiImplicitGain ω g (fun _ ↦ (1 / 2 : ℝ)) c := by
    simp only [semiImplicitLoss_def, semiImplicitGain_def]
    congr 1 with c₁
    congr 1 with c₂
    ring
  have hgain : 0 ≤ semiImplicitGain ω g (fun _ ↦ (1 / 2 : ℝ)) c :=
    semiImplicitGain_nonneg (fun a ha b hb d hd ↦ (hω.pos a ha b hb d hd).le)
      hg.nonneg (fun _ _ ↦ by norm_num) hc
  have hden :
      1 + dt * (semiImplicitGain ω g (fun _ ↦ (1 / 2 : ℝ)) c +
        semiImplicitGain ω g (fun _ ↦ (1 / 2 : ℝ)) c) ≠ 0 := by nlinarith
  rw [semiImplicitStep_def, hgain_loss]
  field_simp [hden]
  ring

/-- Algebraic monotonicity of `semiImplicitStep` when $0 \le p_1(c) \le p_2(c) \le 1$,
$0 \le A_1 \le A_2$, and $0 \le B_2 \le B_1$. -/
theorem semiImplicitStep_mono_of_gain_loss {ω : ℝ → ℝ → ℝ → ℝ} {g p₁ p₂ : ℝ → ℝ} {dt c : ℝ}
    (hp₁0 : 0 ≤ p₁ c) (hp₂1 : p₂ c ≤ 1) (hp12 : p₁ c ≤ p₂ c)
    (hA1 : 0 ≤ semiImplicitGain ω g p₁ c)
    (hA12 : semiImplicitGain ω g p₁ c ≤ semiImplicitGain ω g p₂ c)
    (hB2 : 0 ≤ semiImplicitLoss ω g p₂ c)
    (hB21 : semiImplicitLoss ω g p₂ c ≤ semiImplicitLoss ω g p₁ c)
    (hdt : 0 < dt) :
    semiImplicitStep ω g dt p₁ c ≤ semiImplicitStep ω g dt p₂ c := by
  rw [semiImplicitStep_def, semiImplicitStep_def]
  have hd1 : 0 < 1 + dt * (semiImplicitGain ω g p₁ c + semiImplicitLoss ω g p₁ c) := by
    nlinarith
  have hd2 : 0 < 1 + dt * (semiImplicitGain ω g p₂ c + semiImplicitLoss ω g p₂ c) := by
    nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  set A₁ := semiImplicitGain ω g p₁ c
  set A₂ := semiImplicitGain ω g p₂ c
  set B₁ := semiImplicitLoss ω g p₁ c
  set B₂ := semiImplicitLoss ω g p₂ c
  have hA2 : 0 ≤ A₂ := le_trans hA1 hA12
  have h1 : 0 ≤ dt * (A₂ * (1 - p₁ c) - A₁ * (1 - p₂ c)) := by
    have : A₁ * (1 - p₂ c) ≤ A₂ * (1 - p₁ c) :=
      mul_le_mul hA12 (by linarith) (by linarith) hA2
    nlinarith
  have h2 : 0 ≤ dt * (p₂ c * B₁ - p₁ c * B₂) := by
    have : p₁ c * B₂ ≤ p₂ c * B₁ :=
      mul_le_mul hp12 hB21 hB2 (by linarith)
    nlinarith
  have h3 : 0 ≤ dt ^ 2 * (A₂ * B₁ - A₁ * B₂) := by
    have : A₁ * B₂ ≤ A₂ * B₁ :=
      mul_le_mul hA12 hB21 hB2 hA2
    have : 0 < dt ^ 2 := sq_pos_of_pos hdt
    nlinarith
  linarith [show (p₂ c + dt * A₂) * (1 + dt * (A₁ + B₁)) -
      (p₁ c + dt * A₁) * (1 + dt * (A₂ + B₂)) =
      (p₂ c - p₁ c) + dt * (A₂ * (1 - p₁ c) - A₁ * (1 - p₂ c)) +
      dt * (p₂ c * B₁ - p₁ c * B₂) + dt ^ 2 * (A₂ * B₁ - A₁ * B₂) by ring]

/-- Order-preservation (monotonicity in $p$) of `semiImplicitStep` on $[0, 1]$-valued functions
with integrable gain and loss terms. -/
theorem semiImplicitStep_mono {ω : ℝ → ℝ → ℝ → ℝ} {g p₁ p₂ : ℝ → ℝ} {dt c : ℝ}
    (hω : Assumption1 ω) (hg : IsConnectivityDensity g)
    (hp₁ : ∀ x ∈ connDomain, 0 ≤ p₁ x ∧ p₁ x ≤ 1)
    (hp₂ : ∀ x ∈ connDomain, 0 ≤ p₂ x ∧ p₂ x ≤ 1)
    (hle : ∀ x ∈ connDomain, p₁ x ≤ p₂ x)
    (hGainInt1 : ∀ c₁ ∈ connDomain,
      IntegrableOn (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂ * p₁ c₁ * p₁ c₂) connDomain)
    (hGainInt2 : ∀ c₁ ∈ connDomain,
      IntegrableOn (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂ * p₂ c₁ * p₂ c₂) connDomain)
    (hGainOut1 : IntegrableOn
      (fun c₁ ↦ ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ * p₁ c₁ * p₁ c₂) connDomain)
    (hGainOut2 : IntegrableOn
      (fun c₁ ↦ ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ * p₂ c₁ * p₂ c₂) connDomain)
    (hLossInt1 : ∀ c₁ ∈ connDomain,
      IntegrableOn (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂ * (1 - p₁ c₁) * (1 - p₁ c₂)) connDomain)
    (hLossInt2 : ∀ c₁ ∈ connDomain,
      IntegrableOn (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂ * (1 - p₂ c₁) * (1 - p₂ c₂)) connDomain)
    (hLossOut1 : IntegrableOn
      (fun c₁ ↦ ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ * (1 - p₁ c₁) * (1 - p₁ c₂))
      connDomain)
    (hLossOut2 : IntegrableOn
      (fun c₁ ↦ ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ * (1 - p₂ c₁) * (1 - p₂ c₂))
      connDomain)
    (hdt : 0 < dt) (hc : c ∈ connDomain) :
    semiImplicitStep ω g dt p₁ c ≤ semiImplicitStep ω g dt p₂ c := by
  have hωnn : ∀ a ∈ connDomain, ∀ b ∈ connDomain, ∀ d ∈ connDomain, 0 ≤ ω a b d :=
    fun a ha b hb d hd ↦ (hω.pos a ha b hb d hd).le
  have hA12 : semiImplicitGain ω g p₁ c ≤ semiImplicitGain ω g p₂ c := by
    rw [semiImplicitGain_def, semiImplicitGain_def]
    refine setIntegral_mono_on hGainOut1 hGainOut2 measurableSet_connDomain fun c₁ hc₁ ↦ ?_
    refine setIntegral_mono_on (hGainInt1 c₁ hc₁) (hGainInt2 c₁ hc₁)
      measurableSet_connDomain fun c₂ hc₂ ↦ ?_
    have h1 := hωnn c hc c₁ hc₁ c₂ hc₂
    have h2 := hg.nonneg c₁ hc₁
    have h3 := hg.nonneg c₂ hc₂
    have h4 : p₁ c₁ * p₁ c₂ ≤ p₂ c₁ * p₂ c₂ :=
      mul_le_mul (hle c₁ hc₁) (hle c₂ hc₂) (hp₁ c₂ hc₂).1 (hp₂ c₁ hc₁).1
    have h5 : 0 ≤ ω c c₁ c₂ * g c₁ * g c₂ := by positivity
    calc ω c c₁ c₂ * g c₁ * g c₂ * p₁ c₁ * p₁ c₂
        = (ω c c₁ c₂ * g c₁ * g c₂) * (p₁ c₁ * p₁ c₂) := by ring
      _ ≤ (ω c c₁ c₂ * g c₁ * g c₂) * (p₂ c₁ * p₂ c₂) :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = ω c c₁ c₂ * g c₁ * g c₂ * p₂ c₁ * p₂ c₂ := by ring
  have hB21 : semiImplicitLoss ω g p₂ c ≤ semiImplicitLoss ω g p₁ c := by
    rw [semiImplicitLoss_def, semiImplicitLoss_def]
    refine setIntegral_mono_on hLossOut2 hLossOut1 measurableSet_connDomain fun c₁ hc₁ ↦ ?_
    refine setIntegral_mono_on (hLossInt2 c₁ hc₁) (hLossInt1 c₁ hc₁)
      measurableSet_connDomain fun c₂ hc₂ ↦ ?_
    have h1 := hωnn c hc c₁ hc₁ c₂ hc₂
    have h2 := hg.nonneg c₁ hc₁
    have h3 := hg.nonneg c₂ hc₂
    have h4 : (1 - p₂ c₁) * (1 - p₂ c₂) ≤ (1 - p₁ c₁) * (1 - p₁ c₂) :=
      mul_le_mul (sub_le_sub_left (hle c₁ hc₁) 1) (sub_le_sub_left (hle c₂ hc₂) 1)
        (sub_nonneg.mpr (hp₂ c₂ hc₂).2) (sub_nonneg.mpr (hp₁ c₁ hc₁).2)
    have h5 : 0 ≤ ω c c₁ c₂ * g c₁ * g c₂ := by positivity
    calc ω c c₁ c₂ * g c₁ * g c₂ * (1 - p₂ c₁) * (1 - p₂ c₂)
        = (ω c c₁ c₂ * g c₁ * g c₂) * ((1 - p₂ c₁) * (1 - p₂ c₂)) := by ring
      _ ≤ (ω c c₁ c₂ * g c₁ * g c₂) * ((1 - p₁ c₁) * (1 - p₁ c₂)) :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = ω c c₁ c₂ * g c₁ * g c₂ * (1 - p₁ c₁) * (1 - p₁ c₂) := by ring
  exact semiImplicitStep_mono_of_gain_loss (hp₁ c hc).1 (hp₂ c hc).2 (hle c hc)
    (semiImplicitGain_nonneg hωnn hg.nonneg (fun x hx ↦ (hp₁ x hx).1) hc) hA12
    (semiImplicitLoss_nonneg hωnn hg.nonneg (fun x hx ↦ (hp₂ x hx).2) hc) hB21 hdt

/-! ### 2. Section 5.2: Benchmark Connectivity Densities and Interaction Kernels -/

/-- First benchmark connectivity density $g_1(c) := \frac{c}{2}\mathbf{1}_{(0, 2]}(c)$. -/
noncomputable def g₁ (c : ℝ) : ℝ := (c / 2) * Set.indicator (Ioc 0 2) 1 c

/-- Unfolding lemma for `g₁`. -/
private lemma g₁_def (c : ℝ) : g₁ c = (c / 2) * Set.indicator (Ioc 0 2) 1 c := rfl

/-- First benchmark ternary interaction kernel $\omega_1(c, c_*, c_{**}) := c\,c_*\,c_{**}$. -/
def ω₁ (c c₁ c₂ : ℝ) : ℝ := c * c₁ * c₂

/-- Unfolding lemma for `ω₁`. -/
private lemma ω₁_def (c c₁ c₂ : ℝ) : ω₁ c c₁ c₂ = c * c₁ * c₂ := rfl

private lemma g₁_eq_indicator (c : ℝ) :
    g₁ c = Set.indicator (Ioc 0 2) (fun x ↦ x / 2) c := by
  by_cases hc : c ∈ Ioc 0 2 <;> simp [g₁_def, hc]

/-- Verification that `g₁` is a normalized probability density on $\mathbb{R}_+$. -/
theorem isConnectivityDensity_g₁ : IsConnectivityDensity g₁ where
  nonneg c _ := by
    rw [g₁_eq_indicator]
    exact indicator_nonneg (fun x hx ↦ by linarith [hx.1]) c
  integrable := by
    have h_eq : EqOn g₁ (Set.indicator (Ioc 0 2) (fun x ↦ x / 2)) connDomain :=
      fun c _ ↦ g₁_eq_indicator c
    rw [integrableOn_congr_fun h_eq measurableSet_connDomain]
    exact ((continuous_id.div_const 2).integrableOn_Ioc.integrable_indicator
      measurableSet_Ioc).integrableOn
  integral_eq_one := by
    have h_eq : EqOn g₁ (Set.indicator (Ioc 0 2) (fun x ↦ x / 2)) connDomain :=
      fun c _ ↦ g₁_eq_indicator c
    rw [setIntegral_congr_fun measurableSet_connDomain h_eq,
      setIntegral_indicator measurableSet_Ioc, connDomain_def,
      inter_eq_right.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_div, integral_id]
    norm_num

/-- Verification that $\omega_1(c, c_*, c_{**}) = c\,c_*\,c_{**}$ satisfies Assumption 1. -/
theorem assumption1_ω₁ : Assumption1 ω₁ where
  pos c hc c₁ hc₁ c₂ hc₂ := by
    rw [ω₁_def]
    have h1 : 0 < c := hc
    have h2 : 0 < c₁ := hc₁
    have h3 : 0 < c₂ := hc₂
    positivity
  symm c _ c₁ _ c₂ _ := by
    rw [ω₁_def, ω₁_def]
    ring

private lemma ae_mem_Ioc_of_eq_zero_outside {g : ℝ → ℝ} (hg : ∀ c ∉ Ioc 0 2, g c = 0) :
    ∀ᵐ c ∂(connMeasure g), c ∈ Ioc 0 2 := by
  rw [ae_iff, connMeasure_def]
  change (connLebMeasure.withDensity fun c ↦ ENNReal.ofReal (g c)) (Ioc 0 2)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioc.compl, connLebMeasure_def,
    Measure.restrict_restrict measurableSet_Ioc.compl]
  have h0 : EqOn (fun c ↦ ENNReal.ofReal (g c)) 0 ((Ioc 0 2)ᶜ ∩ connDomain) := by
    intro c hc
    simp [hg c hc.1]
  rw [setLIntegral_congr_fun (measurableSet_Ioc.compl.inter measurableSet_connDomain) h0]
  simp

private lemma ae_mem_connDomain (g : ℝ → ℝ) :
    ∀ᵐ c ∂(connMeasure g), c ∈ connDomain := by
  rw [ae_iff, connMeasure_def]
  change (connLebMeasure.withDensity fun c ↦ ENNReal.ofReal (g c)) connDomainᶜ = 0
  rw [withDensity_apply _ measurableSet_connDomain.compl, connLebMeasure_def,
    Measure.restrict_restrict measurableSet_connDomain.compl]
  simp

/-- Verification that $(\omega_1, g_1)$ satisfies Assumption 2 with
$\|\omega_1\|_{L^\infty} \le 8$. -/
theorem assumption2_ω₁_g₁ : Assumption2 ω₁ g₁ where
  toAssumption1 := assumption1_ω₁
  mem_Linf := by
    have : IsProbabilityMeasure (connMeasure g₁) :=
      isProbabilityMeasure_connMeasure isConnectivityDensity_g₁
    have hae1 : ∀ᵐ c ∂(connMeasure g₁), c ∈ Ioc 0 2 :=
      ae_mem_Ioc_of_eq_zero_outside fun c hc ↦ by simp [g₁_def, hc]
    have hae_prod : ∀ᵐ p : ℝ × ℝ × ℝ ∂((connMeasure g₁).prod
        ((connMeasure g₁).prod (connMeasure g₁))),
        p.1 ∈ Ioc 0 2 ∧ p.2.1 ∈ Ioc 0 2 ∧ p.2.2 ∈ Ioc 0 2 :=
      (Measure.quasiMeasurePreserving_fst.ae hae1).and
        ((Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hae1)).and
          (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hae1)))
    have hbnd : ∀ᵐ p : ℝ × ℝ × ℝ ∂((connMeasure g₁).prod
        ((connMeasure g₁).prod (connMeasure g₁))),
        ‖ω₁ p.1 p.2.1 p.2.2‖ ≤ 8 := by
      refine hae_prod.mono fun p hp ↦ ?_
      rcases hp with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
      rw [ω₁_def, Real.norm_of_nonneg (by positivity)]
      have h12 : p.1 * p.2.1 ≤ 4 := by nlinarith
      nlinarith
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ ↦ ω₁ p.1 p.2.1 p.2.2)
        ((connMeasure g₁).prod ((connMeasure g₁).prod (connMeasure g₁))) :=
      ((measurable_fst.mul measurable_snd.fst).mul measurable_snd.snd).aestronglyMeasurable
    rw [eLpNorm_exponent_top]
    · exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound hbnd) ENNReal.ofReal_lt_top
    · exact hmeas

/-- Second benchmark connectivity density $g_2(c) := \frac{1}{2}\mathbf{1}_{(0, 2]}(c)$. -/
noncomputable def g₂ (c : ℝ) : ℝ := (1 / 2) * Set.indicator (Ioc 0 2) 1 c

/-- Unfolding lemma for `g₂`. -/
private lemma g₂_def (c : ℝ) : g₂ c = (1 / 2) * Set.indicator (Ioc 0 2) 1 c := rfl

/-- Positive-floor confidence-bound ternary kernel
$\omega_2(c, c_*, c_{**}) := \mathbf{1}_{|c_* - c_{**}| \le 1} +
\frac{1}{2}\mathbf{1}_{|c_* - c_{**}| > 1}$. -/
noncomputable def ω₂ (_c c₁ c₂ : ℝ) : ℝ := if |c₁ - c₂| ≤ 1 then 1 else 1 / 2

/-- Unfolding lemma for `ω₂`. -/
private lemma ω₂_def (c c₁ c₂ : ℝ) : ω₂ c c₁ c₂ = if |c₁ - c₂| ≤ 1 then 1 else 1 / 2 := rfl

/-- Raw confidence-bound indicator kernel $\mathbf{1}_{\{|c_* - c_{**}| \le 1\}}$. -/
noncomputable def ω₂Indicator (_c c₁ c₂ : ℝ) : ℝ :=
  Set.indicator {p : ℝ × ℝ | |p.1 - p.2| ≤ 1} 1 (c₁, c₂)

/-- Unfolding lemma for `ω₂Indicator`. -/
private lemma ω₂Indicator_def (c c₁ c₂ : ℝ) :
    ω₂Indicator c c₁ c₂ = Set.indicator {p : ℝ × ℝ | |p.1 - p.2| ≤ 1} 1 (c₁, c₂) := rfl

private lemma g₂_eq_indicator (c : ℝ) :
    g₂ c = Set.indicator (Ioc 0 2) (fun _ ↦ (1 / 2 : ℝ)) c := by
  by_cases hc : c ∈ Ioc 0 2 <;> simp [g₂_def, hc]

/-- Verification that `g₂` is a normalized probability density on $\mathbb{R}_+$. -/
theorem isConnectivityDensity_g₂ : IsConnectivityDensity g₂ where
  nonneg c _ := by
    rw [g₂_eq_indicator]
    exact indicator_nonneg (fun _ _ ↦ by norm_num) c
  integrable := by
    have h_eq : EqOn g₂ (Set.indicator (Ioc 0 2) (fun _ ↦ (1 / 2 : ℝ))) connDomain :=
      fun c _ ↦ g₂_eq_indicator c
    rw [integrableOn_congr_fun h_eq measurableSet_connDomain]
    exact (continuous_const.integrableOn_Ioc.integrable_indicator
      measurableSet_Ioc).integrableOn
  integral_eq_one := by
    have h_eq : EqOn g₂ (Set.indicator (Ioc 0 2) (fun _ ↦ (1 / 2 : ℝ))) connDomain :=
      fun c _ ↦ g₂_eq_indicator c
    rw [setIntegral_congr_fun measurableSet_connDomain h_eq,
      setIntegral_indicator measurableSet_Ioc, connDomain_def,
      inter_eq_right.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_const]
    norm_num

/-- Verification that `ω₂` satisfies Assumption 1. -/
theorem assumption1_ω₂ : Assumption1 ω₂ where
  pos c _ c₁ _ c₂ _ := by
    rw [ω₂_def]
    split_ifs <;> norm_num
  symm c _ c₁ _ c₂ _ := by
    rw [ω₂_def, ω₂_def, abs_sub_comm]

/-- Verification that $(\omega_2, g)$ satisfies Assumption 2 for any connectivity density $g$. -/
theorem assumption2_ω₂ (g : ℝ → ℝ) : Assumption2 ω₂ g where
  toAssumption1 := assumption1_ω₂
  mem_Linf := by
    have hbnd : ∀ p : ℝ × ℝ × ℝ, ‖ω₂ p.1 p.2.1 p.2.2‖ ≤ 1 := by
      intro p
      rw [ω₂_def]
      split_ifs <;> norm_num
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ ↦ ω₂ p.1 p.2.1 p.2.2)
        ((connMeasure g).prod ((connMeasure g).prod (connMeasure g))) :=
      (measurable_const.ite
        (measurableSet_le (measurable_snd.fst.sub measurable_snd.snd).norm measurable_const)
        measurable_const).aestronglyMeasurable
    rw [eLpNorm_exponent_top]
    · exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hbnd))
        ENNReal.ofReal_lt_top
    · exact hmeas

/-- Properties of `ω₂Indicator`: nonnegativity, symmetry in $(c_*, c_{**})$, and
$L^\infty(\mathbb{R}_+^3, \mu^3)$ membership. -/
theorem ω₂Indicator_properties (g : ℝ → ℝ) :
    (∀ c c₁ c₂, 0 ≤ ω₂Indicator c c₁ c₂) ∧
    (∀ c c₁ c₂, ω₂Indicator c c₁ c₂ = ω₂Indicator c c₂ c₁) ∧
    eLpNorm (fun p : ℝ × ℝ × ℝ ↦ ω₂Indicator p.1 p.2.1 p.2.2) ⊤
      ((connMeasure g).prod ((connMeasure g).prod (connMeasure g))) < ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · intro c c₁ c₂
    rw [ω₂Indicator_def]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · intro c c₁ c₂
    by_cases h : |c₁ - c₂| ≤ 1
    · have h' : |c₂ - c₁| ≤ 1 := by rwa [abs_sub_comm]
      simp [ω₂Indicator_def, h, h']
    · have h' : ¬ |c₂ - c₁| ≤ 1 := by rwa [abs_sub_comm]
      simp [ω₂Indicator_def, h, h']
  · have hbnd : ∀ p : ℝ × ℝ × ℝ, ‖ω₂Indicator p.1 p.2.1 p.2.2‖ ≤ 1 := by
      intro p
      by_cases h : |p.2.1 - p.2.2| ≤ 1 <;> simp [ω₂Indicator_def, h]
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ ↦ ω₂Indicator p.1 p.2.1 p.2.2)
        ((connMeasure g).prod ((connMeasure g).prod (connMeasure g))) :=
      ((measurable_const.indicator
        (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const)).comp
        measurable_snd).aestronglyMeasurable
    rw [eLpNorm_exponent_top]
    · exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hbnd))
        ENNReal.ofReal_lt_top
    · exact hmeas

/-- Third benchmark connectivity density $g_3(c) := \frac{1}{10}e^{-c/10}$. -/
noncomputable def g₃ (c : ℝ) : ℝ := (1 / 10) * Real.exp (-(1 / 10) * c)

/-- Unfolding lemma for `g₃`. -/
private lemma g₃_def (c : ℝ) : g₃ c = (1 / 10) * Real.exp (-(1 / 10) * c) := rfl

/-- Verification that `g₃` is a normalized probability density on $\mathbb{R}_+$. -/
theorem isConnectivityDensity_g₃ : IsConnectivityDensity g₃ where
  nonneg c _ := by
    rw [g₃_def]
    positivity
  integrable :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 10 : ℝ) < 0) 0).const_mul (1 / 10)
  integral_eq_one := by
    change ∫ c in Ioi (0 : ℝ), (1 / 10 : ℝ) * Real.exp (-(1 / 10) * c) = 1
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 10 : ℝ) < 0) 0]
    norm_num

/-! ### 3. Sections 5.3 & 5.4: Exact Analytical Equilibrium Values -/

private lemma hasDerivAt_antideriv_id_mul_exp {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ ((a * t - 1) / a ^ 2) * Real.exp (a * t)) (x * Real.exp (a * x)) x := by
  have h1 : HasDerivAt (fun t ↦ (a * t - 1) / a ^ 2) (a / a ^ 2) x := by
    simpa using (((hasDerivAt_id x).const_mul a).sub_const 1).div_const (a ^ 2)
  have h2 : HasDerivAt (fun t ↦ Real.exp (a * t)) (Real.exp (a * x) * a) x := by
    simpa using ((hasDerivAt_id x).const_mul a).exp
  convert h1.mul h2 using 1
  field_simp [ha]
  ring

private lemma tendsto_antideriv_id_mul_exp {a : ℝ} (ha : a < 0) :
    Tendsto (fun t ↦ ((a * t - 1) / a ^ 2) * Real.exp (a * t)) atTop (𝓝 0) := by
  have hpos : 0 < -a := neg_pos.mpr ha
  have hlin : Tendsto (fun t : ℝ ↦ (-a) * t) atTop atTop :=
    tendsto_id.const_mul_atTop hpos
  have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (a * t)) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
    have h0' : Tendsto (fun t : ℝ ↦ ((-a) * t) * Real.exp (a * t)) atTop (𝓝 0) := by
      simpa [Function.comp_def, pow_one, neg_mul] using h0
    convert h0'.const_mul ((-a)⁻¹) using 1
    · ext t
      field_simp [ha.ne]
    · simp
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    simpa [Function.comp_def] using h0
  convert (h1.const_mul (1 / a)).sub (h2.const_mul (1 / a ^ 2)) using 1
  · ext t
    field_simp [ha.ne]
  · simp

private lemma integrableOn_id_mul_exp_Ioi {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun x ↦ x * Real.exp (a * x)) (Ioi 0) := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ -(((a * t - 1) / a ^ 2) * Real.exp (a * t)))
        (-(x * Real.exp (a * x))) x :=
    fun x _ ↦ (hasDerivAt_antideriv_id_mul_exp ha.ne x).neg
  have hnonpos : ∀ x ∈ Ioi (0 : ℝ), -(x * Real.exp (a * x)) ≤ 0 := by
    intro x hx
    have hx' : 0 < x := hx
    have hexp : 0 ≤ Real.exp (a * x) := (Real.exp_pos _).le
    nlinarith
  have hcont : ContinuousWithinAt
      (fun t ↦ -(((a * t - 1) / a ^ 2) * Real.exp (a * t))) (Ici 0) 0 :=
    (((((continuous_const.mul continuous_id).sub continuous_const).div_const (a ^ 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg).continuousWithinAt
  have htend : Tendsto (fun t ↦ -(((a * t - 1) / a ^ 2) * Real.exp (a * t))) atTop (𝓝 0) := by
    simpa using (tendsto_antideriv_id_mul_exp ha).neg
  simpa using (integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos htend).neg

private lemma integral_id_mul_exp_Ioi {a : ℝ} (ha : a < 0) :
    (∫ x in Ioi (0 : ℝ), x * Real.exp (a * x)) = 1 / a ^ 2 := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ ((a * t - 1) / a ^ 2) * Real.exp (a * t))
        (x * Real.exp (a * x)) x :=
    fun x _ ↦ hasDerivAt_antideriv_id_mul_exp ha.ne x
  have hcont : ContinuousWithinAt
      (fun t ↦ ((a * t - 1) / a ^ 2) * Real.exp (a * t)) (Ici 0) 0 :=
    ((((continuous_const.mul continuous_id).sub continuous_const).div_const (a ^ 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_id_mul_exp_Ioi ha) (tendsto_antideriv_id_mul_exp ha)]
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]
  ring

/-- Exponential connectivity density $g_{\mathrm{exp}}(c) := e^{-c}$ on $\mathbb{R}_+$. -/
noncomputable def gExp (c : ℝ) : ℝ := Real.exp (-c)

/-- Unfolding lemma for `gExp`. -/
lemma gExp_def (c : ℝ) : gExp c = Real.exp (-c) := rfl

/-- Verification that $g_{\mathrm{exp}}(c) = e^{-c}$ is a connectivity density on $\mathbb{R}_+$. -/
theorem isConnectivityDensity_gExp : IsConnectivityDensity gExp where
  nonneg c _ := (Real.exp_pos (-c)).le
  integrable := integrableOn_exp_neg_Ioi 0
  integral_eq_one := integral_exp_neg_Ioi_zero

/-- Exact mean connectivity $m_C = \int_{\mathbb{R}_+} c e^{-c}\,\mathrm{d}c = 1$ for `gExp`. -/
theorem meanConnectivity_gExp : meanConnectivity gExp = 1 := by
  rw [meanConnectivity_def, connDomain_def]
  have h_eq : (fun c : ℝ ↦ c * gExp c) = fun c : ℝ ↦ c * Real.exp ((-1) * c) := by
    ext c
    simp [gExp_def]
  rw [h_eq, integral_id_mul_exp_Ioi (by norm_num : (-1 : ℝ) < 0)]
  norm_num

/-- Product connectivity interaction kernel $B(c, c_*) := c\,c_*$. -/
def bProd (c c₁ : ℝ) : ℝ := c * c₁

/-- Unfolding lemma for `bProd`. -/
lemma bProd_def (c c₁ : ℝ) : bProd c c₁ = c * c₁ := rfl

/-- Influencer-proportional connectivity kernel $B_{\mathrm{inf}}(c, c_*) := c_*$. -/
def bInfluencer (_c c₁ : ℝ) : ℝ := c₁

/-- Unfolding lemma for `bInfluencer`. -/
lemma bInfluencer_def (c c₁ : ℝ) : bInfluencer c c₁ = c₁ := rfl

/-- Collision rate $\Gamma_B(c) = c$ for $B(c, c_*) = c\,c_*$ and $g(c) = e^{-c}$. -/
theorem scatteringRate_bProd_gExp (c : ℝ) : scatteringRate bProd gExp c = c := by
  rw [scatteringRate_def]
  have h_eq : (fun c₁ : ℝ ↦ bProd c c₁ * gExp c₁) = fun c₁ : ℝ ↦ c * (c₁ * gExp c₁) := by
    ext c₁; simp only [bProd_def]; ring
  rw [h_eq, integral_const_mul, ← meanConnectivity_def, meanConnectivity_gExp, mul_one]

/-- For the symmetric kernel $B(c, c_*) = c\,c_*$ and $g(c) = e^{-c}$, the normalized adjoint
eigenfunction is $m(c) = 1$, yielding $\int_{\mathbb{R}_+} m(c) e^{-c} g(c)\,\mathrm{d}c = 1/2$. -/
theorem bProd_gExp_normalized_adjoint_and_equilibrium :
    (∫ c in connDomain, (1 : ℝ) * gExp c = 1) ∧
    (∀ c : ℝ, scatteringRate bProd gExp c * 1 =
      scatteringAdjointOp bProd gExp (fun _ ↦ 1) c) ∧
    (∫ c in connDomain, (1 : ℝ) * Real.exp (-c) * gExp c = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [isConnectivityDensity_gExp.integral_eq_one]
  · intro c
    rw [scatteringRate_def, scatteringAdjointOp_def, mul_one]
    congr 1 with c₁
    rw [bProd_def, bProd_def]
    ring
  · rw [connDomain_def]
    have h_eq : (fun c : ℝ ↦ (1 : ℝ) * Real.exp (-c) * gExp c) =
        fun c : ℝ ↦ Real.exp (-2 * c) := by
      ext c
      rw [gExp_def, one_mul, ← Real.exp_add]
      ring_nf
    rw [h_eq, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
    norm_num

/-- For the influencer-proportional kernel $B_{\mathrm{inf}}(c, c_*) = c_*$ and $g(c) = e^{-c}$,
$m(c) = c$ is the normalized adjoint eigenfunction and the exact asymptotic equilibrium value
for $p(c, 0) = e^{-c} g(c)$ is $\int_{\mathbb{R}_+} c e^{-c} g(c)\,\mathrm{d}c = 1 / 4$. -/
theorem bInfluencer_gExp_normalized_adjoint_and_equilibrium :
    (∫ c in connDomain, c * gExp c = 1) ∧
    (∀ c : ℝ, scatteringRate bInfluencer gExp c * c =
      scatteringAdjointOp bInfluencer gExp (fun x ↦ x) c) ∧
    (∫ c in connDomain, c * Real.exp (-c) * gExp c = 1 / 4) := by
  refine ⟨meanConnectivity_gExp, ?_, ?_⟩
  · intro c
    have hrate : scatteringRate bInfluencer gExp c = 1 := by
      rw [scatteringRate_def]
      simpa [bInfluencer_def, ← meanConnectivity_def] using meanConnectivity_gExp
    have hadj : scatteringAdjointOp bInfluencer gExp (fun x ↦ x) c = c := by
      rw [scatteringAdjointOp_def]
      have h_eq : (fun c₁ : ℝ ↦ bInfluencer c₁ c * c₁ * gExp c₁) =
          fun c₁ : ℝ ↦ c * (c₁ * gExp c₁) := by
        ext c₁
        rw [bInfluencer_def]
        ring
      rw [h_eq, integral_const_mul, ← meanConnectivity_def, meanConnectivity_gExp, mul_one]
    rw [hrate, hadj, one_mul]
  · rw [connDomain_def]
    have h_eq : (fun c : ℝ ↦ c * Real.exp (-c) * gExp c) =
        fun c : ℝ ↦ c * Real.exp (-2 * c) := by
      ext c
      rw [gExp_def, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [h_eq, integral_id_mul_exp_Ioi (by norm_num : (-2 : ℝ) < 0)]
    norm_num

/-- Continuous-opinion compromise weight $K(c, c_*) := \frac{c_*}{c + c_*}$. -/
noncomputable def kCont (c c₁ : ℝ) : ℝ := c₁ / (c + c₁)

/-- Unfolding lemma for `kCont`. -/
lemma kCont_def (c c₁ : ℝ) : kCont c c₁ = c₁ / (c + c₁) := rfl

/-- Verification of Assumption 4 for $B \equiv 1$, $K(c, c_*) = c_* / (c + c_*)$, and
$g_{\mathrm{exp}}(c) = e^{-c}$. -/
theorem assumption4_cont_gExp : Assumption4 (fun _ _ ↦ 1) kCont gExp where
  pos_B _ _ _ _ := zero_lt_one
  pos_K c hc c₁ hc₁ := by
    rw [kCont_def]
    have h1 : 0 < c := hc
    have h2 : 0 < c₁ := hc₁
    positivity
  mem_Linf := by
    have : IsProbabilityMeasure (connMeasure gExp) :=
      isProbabilityMeasure_connMeasure isConnectivityDensity_gExp
    have hae : ∀ᵐ p : ℝ × ℝ ∂((connMeasure gExp).prod (connMeasure gExp)),
        p.1 ∈ connDomain ∧ p.2 ∈ connDomain :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_mem_connDomain gExp)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_mem_connDomain gExp))
    have hbnd : ∀ᵐ p : ℝ × ℝ ∂((connMeasure gExp).prod (connMeasure gExp)),
        ‖(1 : ℝ) * kCont p.1 p.2‖ ≤ 1 := by
      refine hae.mono fun p hp ↦ ?_
      have h1 : 0 < p.1 := hp.1
      have h2 : 0 < p.2 := hp.2
      rw [kCont_def, one_mul, Real.norm_of_nonneg (by positivity), div_le_one (by linarith)]
      linarith
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (1 : ℝ) * kCont p.1 p.2)
        ((connMeasure gExp).prod (connMeasure gExp)) :=
      (measurable_const.mul
        (measurable_snd.div (measurable_fst.add measurable_snd))).aestronglyMeasurable
    rw [eLpNorm_exponent_top]
    · exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound hbnd) ENNReal.ofReal_lt_top
    · exact hmeas

/-- In Section 5.4 with $B \equiv 1$, $K(c, c_*) = c_* / (c + c_*)$, $g(c) = e^{-c}$, and
$m_w(c, 0) = e^{-c}$, $m^{BK}(c) = c$ is the normalized adjoint eigenfunction and the exact
asymptotic average opinion is $\rho_w = \int_{\mathbb{R}_+} c e^{-2c}\,\mathrm{d}c = 1/4$. -/
theorem cont_opinion_gExp_normalized_adjoint_and_equilibrium :
    (∫ c in connDomain, c * gExp c = 1) ∧
    (∀ c : ℝ, scatteringRate (fun a b ↦ 1 * kCont a b) gExp c * c =
      scatteringAdjointOp (fun a b ↦ 1 * kCont a b) gExp (fun x ↦ x) c) ∧
    (∫ c in connDomain, c * Real.exp (-c) * gExp c = 1 / 4) := by
  refine ⟨meanConnectivity_gExp, ?_, bInfluencer_gExp_normalized_adjoint_and_equilibrium.2.2⟩
  intro c
  rw [scatteringRate_def, scatteringAdjointOp_def, ← integral_mul_const]
  congr 1 with c₁
  rw [kCont_def, kCont_def, add_comm c₁ c]
  ring

/-- Fat-tailed inverse-exponential connectivity density $g_{\mathrm{fat}}(c) := e^{-1/c} / c^2$. -/
noncomputable def gFatTail (c : ℝ) : ℝ := Real.exp (-1 / c) / c ^ 2

/-- Unfolding lemma for `gFatTail`. -/
lemma gFatTail_def (c : ℝ) : gFatTail c = Real.exp (-1 / c) / c ^ 2 := rfl

private lemma gFatTail_eq_rpow_on_Ioi :
    EqOn gFatTail
      (fun c : ℝ ↦ (|(-1 : ℝ)| * c ^ ((-1 : ℝ) - 1)) • Real.exp (-(c ^ (-1 : ℝ))))
      (Ioi 0) := by
  intro c hc
  dsimp only
  rw [gFatTail_def, abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one]
  have hrpow2 : c ^ ((-1 : ℝ) - 1) = (c ^ 2)⁻¹ := by
    have h2 : ((-1 : ℝ) - 1) = (-2 : ℝ) := by norm_num
    rw [h2, Real.rpow_neg (le_of_lt hc), Real.rpow_two]
  rw [hrpow2, div_eq_mul_inv, mul_comm, neg_div, one_div]

/-- Verification that $g_{\mathrm{fat}}(c) = e^{-1/c} / c^2$ is a normalized connectivity
density on $\mathbb{R}_+$. -/
theorem isConnectivityDensity_gFatTail : IsConnectivityDensity gFatTail where
  nonneg c _ := by
    rw [gFatTail_def]
    positivity
  integrable := by
    rw [connDomain_def, integrableOn_congr_fun gFatTail_eq_rpow_on_Ioi measurableSet_Ioi]
    exact (integrableOn_Ioi_comp_rpow_iff (fun y ↦ Real.exp (-y))
      (by norm_num : (-1 : ℝ) ≠ 0)).mpr (integrableOn_exp_neg_Ioi 0)
  integral_eq_one := by
    rw [connDomain_def, setIntegral_congr_fun measurableSet_Ioi gFatTail_eq_rpow_on_Ioi,
      integral_comp_rpow_Ioi (fun y ↦ Real.exp (-y)) (by norm_num : (-1 : ℝ) ≠ 0),
      integral_exp_neg_Ioi_zero]

/-! ### 4. Spectral-Gap Counterexample for the Appendix Poincare Inequality -/

/-- Decaying strictly positive symmetric interaction kernel $B_{\mathrm{decay}}(c, c_*) :=
e^{-c - c_*}$ with $\inf_c B_{\mathrm{decay}}(c, c_*) = 0$. -/
noncomputable def bDecay (c c₁ : ℝ) : ℝ := Real.exp (-c - c₁)

/-- Unfolding lemma for `bDecay`. -/
lemma bDecay_def (c c₁ : ℝ) : bDecay c c₁ = Real.exp (-c - c₁) := rfl

/-- Verification that $(B_{\mathrm{decay}}, g_{\mathrm{exp}})$ satisfies Assumption 3. -/
theorem assumption3_bDecay_gExp : Assumption3 bDecay gExp where
  pos _ _ _ _ := Real.exp_pos _
  mem_Linf := by
    have : IsProbabilityMeasure (connMeasure gExp) :=
      isProbabilityMeasure_connMeasure isConnectivityDensity_gExp
    have hae : ∀ᵐ p : ℝ × ℝ ∂((connMeasure gExp).prod (connMeasure gExp)),
        p.1 ∈ connDomain ∧ p.2 ∈ connDomain :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_mem_connDomain gExp)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_mem_connDomain gExp))
    have hbnd : ∀ᵐ p : ℝ × ℝ ∂((connMeasure gExp).prod (connMeasure gExp)),
        ‖bDecay p.1 p.2‖ ≤ 1 := by
      refine hae.mono fun p hp ↦ ?_
      have h1 : 0 < p.1 := hp.1
      have h2 : 0 < p.2 := hp.2
      rw [bDecay_def, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith
    have hmeas : AEStronglyMeasurable (Function.uncurry bDecay)
        ((connMeasure gExp).prod (connMeasure gExp)) :=
      (Real.measurable_exp.comp (measurable_fst.neg.sub measurable_snd)).aestronglyMeasurable
    rw [eLpNorm_exponent_top]
    · exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound hbnd) ENNReal.ofReal_lt_top
    · exact hmeas

/-- Normalized eigenfunction identities for $n \equiv 1$ and $m \equiv 1$ under
$(B_{\mathrm{decay}}, g_{\mathrm{exp}})$. -/
theorem bDecay_gExp_eigenfunctions :
    (∫ c in connDomain, (1 : ℝ) * gExp c = 1) ∧
    (∫ c in connDomain, (1 : ℝ) * (1 : ℝ) * gExp c = 1) ∧
    (∀ c : ℝ, scatteringOp bDecay gExp (fun _ ↦ 1) c = scatteringRate bDecay gExp c * 1) ∧
    (∀ c : ℝ, scatteringAdjointOp bDecay gExp (fun _ ↦ 1) c =
      scatteringRate bDecay gExp c * 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [isConnectivityDensity_gExp.integral_eq_one]
  · simp [isConnectivityDensity_gExp.integral_eq_one]
  · intro c
    rw [scatteringOp_def, scatteringRate_def, mul_one]
    congr 1 with c₁
    ring
  · intro c
    rw [scatteringAdjointOp_def, scatteringRate_def, mul_one]
    congr 1 with c₁
    rw [bDecay_def, bDecay_def]
    ring_nf

/-- Zero-mean $L^2(\mu_{\mathrm{exp}})$ test function $h_a(c) := \mathbf{1}_{(a, \infty)}(c) -
e^{-a}$ used to refute a uniform positive Poincare constant for $B_{\mathrm{decay}}$. -/
noncomputable def erratumTestFn (a c : ℝ) : ℝ := Set.indicator (Ioi a) 1 c - Real.exp (-a)

/-- Unfolding lemma for `erratumTestFn`. -/
lemma erratumTestFn_def (a c : ℝ) :
    erratumTestFn a c = Set.indicator (Ioi a) 1 c - Real.exp (-a) := rfl

private lemma erratumTestFn_memLp {a : ℝ} (ha : 0 < a) :
    MemLp (erratumTestFn a) 2 (connMeasure gExp) := by
  have : IsProbabilityMeasure (connMeasure gExp) :=
    isProbabilityMeasure_connMeasure isConnectivityDensity_gExp
  have hmeas : AEStronglyMeasurable (erratumTestFn a) (connMeasure gExp) :=
    ((measurable_const.indicator measurableSet_Ioi).sub measurable_const).aestronglyMeasurable
  refine MemLp.of_bound hmeas 1 (Filter.Eventually.of_forall fun c ↦ ?_)
  rw [erratumTestFn_def, Real.norm_eq_abs, abs_le]
  have hexp0 : 0 < Real.exp (-a) := Real.exp_pos _
  have hexp1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  by_cases hc : c ∈ Ioi a <;> simp [hc] <;> constructor <;> linarith

private lemma erratumTestFn_mean_zero {a : ℝ} (ha : 0 < a) :
    ∫ c in connDomain, erratumTestFn a c * gExp c = 0 := by
  rw [connDomain_def]
  have h1 : IntegrableOn (fun c ↦ Set.indicator (Ioi a) (fun x ↦ Real.exp (-x)) c) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).indicator measurableSet_Ioi
  have h2 : IntegrableOn (fun c ↦ Real.exp (-a) * Real.exp (-c)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have h_eq :
      (fun c : ℝ ↦ erratumTestFn a c * gExp c) =
        fun c : ℝ ↦ Set.indicator (Ioi a) (fun x ↦ Real.exp (-x)) c -
          Real.exp (-a) * Real.exp (-c) := by
    ext c
    by_cases hc : c ∈ Ioi a <;> simp [erratumTestFn_def, gExp_def, hc]; ring
  rw [h_eq, integral_sub h1 h2, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi ha.le), integral_exp_neg_Ioi,
    integral_const_mul, integral_exp_neg_Ioi_zero]
  ring

private lemma erratumTestFn_sq_integral {a : ℝ} (ha : 0 < a) :
    ∫ c in connDomain, (erratumTestFn a c) ^ 2 * gExp c =
      Real.exp (-a) * (1 - Real.exp (-a)) := by
  rw [connDomain_def]
  set r := Real.exp (-a)
  have h1 : IntegrableOn (fun c ↦ (1 - 2 * r) *
      Set.indicator (Ioi a) (fun x ↦ Real.exp (-x)) c) (Ioi 0) :=
    ((integrableOn_exp_neg_Ioi 0).indicator measurableSet_Ioi).const_mul _
  have h2 : IntegrableOn (fun c ↦ r ^ 2 * Real.exp (-c)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have h_eq :
      (fun c : ℝ ↦ (erratumTestFn a c) ^ 2 * gExp c) =
        fun c : ℝ ↦ (1 - 2 * r) * Set.indicator (Ioi a) (fun x ↦ Real.exp (-x)) c +
          r ^ 2 * Real.exp (-c) := by
    ext c
    by_cases hc : c ∈ Ioi a
    · simp only [erratumTestFn_def, gExp_def, hc, indicator_of_mem, Pi.one_apply]
      dsimp only [r]
      ring
    · simp only [erratumTestFn_def, gExp_def, hc, not_false_eq_true, indicator_of_notMem]
      dsimp only [r]
      ring
  rw [h_eq, integral_add h1 h2, integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ha.le),
    integral_exp_neg_Ioi, integral_exp_neg_Ioi_zero]
  dsimp only [r]
  ring

private lemma erratumTestFn_sub_sq (a c c₁ : ℝ) :
    (erratumTestFn a c - erratumTestFn a c₁) ^ 2 =
      Set.indicator (Ioi a) 1 c + Set.indicator (Ioi a) 1 c₁ -
        2 * Set.indicator (Ioi a) 1 c * Set.indicator (Ioi a) 1 c₁ := by
  by_cases hc : c ∈ Ioi a <;> by_cases hc₁ : c₁ ∈ Ioi a <;>
    simp only [erratumTestFn_def, hc, hc₁, not_false_eq_true, indicator_of_mem,
      indicator_of_notMem, Pi.one_apply] <;> ring

private lemma erratumTestFn_dirichlet_integral {a : ℝ} (ha : 0 < a) :
    ∫ c in connDomain, ∫ c₁ in connDomain,
      bDecay c c₁ * (erratumTestFn a c - erratumTestFn a c₁) ^ 2 * gExp c₁ * gExp c =
      (1 / 2) * Real.exp (-2 * a) * (1 - Real.exp (-2 * a)) := by
  rw [connDomain_def]
  have hint_exp2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hint_ind : IntegrableOn (fun x : ℝ ↦ Set.indicator (Ioi a) (fun y ↦ Real.exp (-2 * y)) x)
      (Ioi 0) :=
    hint_exp2.indicator measurableSet_Ioi
  have h_ind_val :
      (∫ x in Ioi (0 : ℝ), Set.indicator (Ioi a) (fun y ↦ Real.exp (-2 * y)) x) =
        (1 / 2) * Real.exp (-2 * a) := by
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ha.le),
      integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) a]
    ring
  have h_full_val : (∫ x in Ioi (0 : ℝ), Real.exp (-2 * x)) = 1 / 2 := by
    rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
    norm_num
  have h_inner : ∀ c : ℝ,
      (∫ c₁ in Ioi (0 : ℝ),
        bDecay c c₁ * (erratumTestFn a c - erratumTestFn a c₁) ^ 2 * gExp c₁ * gExp c) =
        ((1 / 2) - Real.exp (-2 * a)) *
          Set.indicator (Ioi a) (fun x ↦ Real.exp (-2 * x)) c +
        ((1 / 2) * Real.exp (-2 * a)) * Real.exp (-2 * c) := by
    intro c
    set u := Set.indicator (Ioi a) (fun x ↦ Real.exp (-2 * x)) c
    have h_eq :
        (fun c₁ : ℝ ↦
          bDecay c c₁ * (erratumTestFn a c - erratumTestFn a c₁) ^ 2 * gExp c₁ * gExp c) =
          fun c₁ : ℝ ↦
            u * Real.exp (-2 * c₁) +
            (Real.exp (-2 * c) - 2 * u) *
              Set.indicator (Ioi a) (fun x ↦ Real.exp (-2 * x)) c₁ := by
      ext c₁
      have hexp : bDecay c c₁ * gExp c₁ * gExp c = Real.exp (-2 * c) * Real.exp (-2 * c₁) := by
        rw [bDecay_def, gExp_def, gExp_def, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hsub := erratumTestFn_sub_sq a c c₁
      calc bDecay c c₁ * (erratumTestFn a c - erratumTestFn a c₁) ^ 2 * gExp c₁ * gExp c
          = (bDecay c c₁ * gExp c₁ * gExp c) *
              (erratumTestFn a c - erratumTestFn a c₁) ^ 2 := by ring
        _ = (Real.exp (-2 * c) * Real.exp (-2 * c₁)) *
              (Set.indicator (Ioi a) 1 c + Set.indicator (Ioi a) 1 c₁ -
                2 * Set.indicator (Ioi a) 1 c * Set.indicator (Ioi a) 1 c₁) := by
            rw [hexp, hsub]
        _ = u * Real.exp (-2 * c₁) +
              (Real.exp (-2 * c) - 2 * u) *
                Set.indicator (Ioi a) (fun x ↦ Real.exp (-2 * x)) c₁ := by
            dsimp only [u]
            by_cases hc : c ∈ Ioi a <;> by_cases hc₁ : c₁ ∈ Ioi a <;>
              simp [hc, hc₁]; ring
    rw [h_eq, integral_add (hint_exp2.const_mul u) (hint_ind.const_mul _),
      integral_const_mul, integral_const_mul, h_full_val, h_ind_val]
    dsimp only [u]
    ring
  simp_rw [h_inner]
  rw [integral_add (hint_ind.const_mul _) (hint_exp2.const_mul _),
    integral_const_mul, integral_const_mul, h_ind_val, h_full_val]
  ring

/-- Counterexample showing that Assumption 3 and eigenfunction normalization ($n = m = 1$)
alone do not yield a positive Poincare constant $\nu_3 > 0$ when $\inf_c B(c, c_*) = 0$:
for $g_{\mathrm{exp}}(c) = e^{-c}$ and $B_{\mathrm{decay}}(c, c_*) = e^{-c - c_*}$, every
$\nu_3 > 0$ admits a nonzero zero-weighted-mean $h \in L^2(\mathbb{R}_+, \mu_{\mathrm{exp}})$
violating the Appendix Poincare inequality. -/
theorem counterexample_lemma1_without_poincare :
    IsConnectivityDensity gExp ∧
    Assumption3 bDecay gExp ∧
    (∀ ν₃ : ℝ, 0 < ν₃ →
      ∃ h : ℝ → ℝ,
        MemLp h 2 (connMeasure gExp) ∧
        (∃ c ∈ connDomain, h c ≠ 0) ∧
        (∫ c in connDomain, h c * gExp c = 0) ∧
        (∫ c in connDomain, ∫ c₁ in connDomain,
          bDecay c c₁ * (h c - h c₁) ^ 2 * gExp c₁ * gExp c <
          ν₃ * ∫ c in connDomain, h c ^ 2 * gExp c)) := by
  refine ⟨isConnectivityDensity_gExp, assumption3_bDecay_gExp, fun ν₃ hν₃ ↦ ?_⟩
  let a : ℝ := |Real.log ν₃| + 1
  have ha : 0 < a := by
    dsimp [a]
    linarith [abs_nonneg (Real.log ν₃)]
  refine ⟨erratumTestFn a, erratumTestFn_memLp ha, ?_, erratumTestFn_mean_zero ha, ?_⟩
  · refine ⟨a + 1, ?_, ?_⟩
    · rw [connDomain_def, mem_Ioi]
      linarith
    · rw [erratumTestFn_def, indicator_of_mem (by simp : a + 1 ∈ Ioi a), Pi.one_apply]
      have hexp1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
  · rw [erratumTestFn_dirichlet_integral ha, erratumTestFn_sq_integral ha]
    have hr_pos : 0 < Real.exp (-a) := Real.exp_pos _
    have hr_lt_one : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr_lt_nu : Real.exp (-a) < ν₃ := by
      have hlog : -a < Real.log ν₃ := by
        have : -Real.log ν₃ ≤ |Real.log ν₃| := neg_le_abs _
        dsimp [a]
        linarith
      calc Real.exp (-a) < Real.exp (Real.log ν₃) := Real.exp_lt_exp.mpr hlog
        _ = ν₃ := Real.exp_log hν₃
    have hexp2a : Real.exp (-2 * a) = Real.exp (-a) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [hexp2a]
    have hfactor : 0 < Real.exp (-a) * (1 - Real.exp (-a)) := by nlinarith
    have hstep1 :
        (1 / 2) * Real.exp (-a) ^ 2 * (1 - Real.exp (-a) ^ 2) <
          Real.exp (-a) * (Real.exp (-a) * (1 - Real.exp (-a))) := by
      have : (1 / 2) * Real.exp (-a) ^ 2 * (1 - Real.exp (-a) ^ 2) =
          ((1 + Real.exp (-a)) / 2) * (Real.exp (-a) * (Real.exp (-a) * (1 - Real.exp (-a)))) := by
        ring
      rw [this]
      nlinarith
    nlinarith

end Papers.arxiv_2407_03375
