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

public import Papers.arxiv_2407_03375.AllenCahn
public import Papers.arxiv_2407_03375.CoevolvingOchrombel
public import Papers.arxiv_2407_03375.ResolventEigenvalue

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Co-evolving Two-Against-One Model and Theorem 6 (Section 4.2)

Formalization of Section 4.2 (`\label{eq:Boltz_c_strong_coev}`--`\label{thm_pos}`,
`main.tex:744-808`) of Burger, Loy, and Rossi, *"Asymptotic and stability analysis of kinetic
models for opinion formation on networks: an Allen-Cahn approach"* (`arXiv:2407.03375v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_03375.coevolvingAllenCahnRhs`,
  `Papers.arxiv_2407_03375.coevolving_allenCahn_derivation`:
  co-evolving nonlocal Allen-Cahn operator and its derivation from the
  $c$-strong Boltzmann equation.
* `Papers.arxiv_2407_03375.coevolvingAllenCahnRhs_zero`,
  `Papers.arxiv_2407_03375.coevolvingAllenCahnRhs_one`,
  `Papers.arxiv_2407_03375.coevolvingAllenCahnRhs_half`:
  constant stationary solutions $p_0 = 0$, $p_1 = 1$, $p_2 = 1/2$ of `\label{coev_stat}`.
* `Papers.arxiv_2407_03375.coevolvingAllenCahnLinearized_zero`,
  `Papers.arxiv_2407_03375.coevolvingAllenCahnLinearized_one`,
  `Papers.arxiv_2407_03375.coevolvingAllenCahnLinearized_half`,
  `Papers.arxiv_2407_03375.coevolvingAllenCahnLinearized_half_eigenvalue_iff`:
  linearization around $0$, $1$, $1/2$ and equivalence with the resolvent operator
  $\mathcal{B}_\lambda$.
* `Papers.arxiv_2407_03375.coevolvingResolventKernel_eLpNorm_top_lt_top`,
  `Papers.arxiv_2407_03375.coevolving_no_neg_eigenvalue_const_perturbation`:
  $L^\infty(\mu^\infty \times \mu^\infty)$ bound for the kernel of $\mathcal{B}_\lambda$ and
  non-existence of negative constant-perturbation eigenvalues (`main.tex:795-801`).
* `Papers.arxiv_2407_03375.coevolving_allenCahn_half_has_pos_eigenvalue`,
  `Papers.arxiv_2407_03375.witness_theorem6_coevolving_allenCahn`:
  **Theorem 6** (`\label{thm_pos}`, `main.tex:804-808`) and unconditional non-degenerate witness.
-/

public section

namespace Papers.arxiv_2407_03375

open Filter MeasureTheory Set
open scoped ENNReal

/-! ### 1. Co-evolving Allen-Cahn Equation and Stationary States (`coev_allen_cahn`) -/

/-- Right-hand side of the co-evolving two-against-one nonlocal Allen-Cahn equation
(`\label{coev_allen_cahn}`, `main.tex:756`):
$\mathcal{D}(p)(c) + \Gamma(c)\,p(c)(1-p(c))(2p(c)-1) + \chi\bigl(\mathcal{T}_P p(c) -
\Gamma_P(c) p(c)\bigr)$. -/
noncomputable def coevolvingAllenCahnRhs (ω : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (g p : ℝ → ℝ) (χ c : ℝ) : ℝ :=
  allenCahnRhs ω g p c + χ * scatteringRhs (normalizedTransitionKernel P g) g p c

/-- Unfolding lemma for `coevolvingAllenCahnRhs`. -/
lemma coevolvingAllenCahnRhs_def (ω : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (g p : ℝ → ℝ) (χ c : ℝ) :
    coevolvingAllenCahnRhs ω P g p χ c =
      allenCahnRhs ω g p c + χ * scatteringRhs (normalizedTransitionKernel P g) g p c := by
  rw [coevolvingAllenCahnRhs]

/-- Resolvent kernel of the co-evolving linearized operator $\mathcal{B}_\lambda$
(`main.tex:777`):
$K_{\mathcal{B},\lambda}(c, c_*) := \frac{G(c, c_*) + \chi P_g(c, c_*)}{\lambda + \Gamma(c)/2 +
\chi \Gamma_P(c)}$. -/
noncomputable def coevolvingResolventKernel (ω : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (χ lam c c₁ : ℝ) : ℝ :=
  (averagedKernel ω g c c₁ + χ * normalizedTransitionKernel P g c c₁) /
    (lam + ternaryRate ω g c / 2 + χ * transitionRate P g c)

/-- Unfolding lemma for `coevolvingResolventKernel`. -/
lemma coevolvingResolventKernel_def (ω : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (χ lam c c₁ : ℝ) :
    coevolvingResolventKernel ω P g χ lam c c₁ =
      (averagedKernel ω g c c₁ + χ * normalizedTransitionKernel P g c c₁) /
        (lam + ternaryRate ω g c / 2 + χ * transitionRate P g c) := by
  rw [coevolvingResolventKernel]

/-- Derivation of the co-evolving nonlocal Allen-Cahn equation for
$\tilde{p}(t, c) = p(t, c) / g(t, c)$ from the $c$-strong Boltzmann equation and the
connectivity equation. -/
theorem coevolving_allenCahn_derivation {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    {g p ptilde : ℝ → ℝ → ℝ} {χ t c : ℝ}
    (hg_ne : g t c ≠ 0) (hptilde : ∀ s, ptilde s c = p s c / g s c)
    (hp_all : ∀ c₁ ∈ connDomain, p t c₁ = ptilde t c₁ * g t c₁)
    (hd_g : HasDerivAt (fun s ↦ g s c)
      (χ * ((∫ c₁ in connDomain, P c c₁ * g t c₁) - g t c)) t)
    (hd_p : HasDerivAt (fun s ↦ p s c)
      (g t c * allenCahnRhs ω (g t) (ptilde t) c +
        χ * ((∫ c₁ in connDomain, P c c₁ * p t c₁) - p t c)) t) :
    HasDerivAt (fun s ↦ ptilde s c) (coevolvingAllenCahnRhs ω P (g t) (ptilde t) χ c) t := by
  have hdiv : HasDerivAt (fun s ↦ p s c / g s c)
      (((g t c * allenCahnRhs ω (g t) (ptilde t) c +
          χ * ((∫ c₁ in connDomain, P c c₁ * p t c₁) - p t c)) * g t c -
        p t c * (χ * ((∫ c₁ in connDomain, P c c₁ * g t c₁) - g t c))) / g t c ^ 2) t :=
    hd_p.div hd_g hg_ne
  have hfun : (fun s ↦ ptilde s c) = fun s ↦ p s c / g s c := funext hptilde
  rw [hfun]
  refine hdiv.congr_deriv ?_
  have hp_eq : ∫ c₁ in connDomain, P c c₁ * p t c₁ =
      g t c * ∫ c₁ in connDomain, normalizedTransitionKernel P (g t) c c₁ * ptilde t c₁ *
        g t c₁ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ hc₁ ↦ ?_
    rw [hp_all c₁ hc₁, normalizedTransitionKernel_def]; field_simp [hg_ne]
  have hg_eq : ∫ c₁ in connDomain, P c c₁ * g t c₁ =
      g t c * ∫ c₁ in connDomain, normalizedTransitionKernel P (g t) c c₁ * g t c₁ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ ?_
    rw [normalizedTransitionKernel_def]; field_simp [hg_ne]
  have hpt : p t c = ptilde t c * g t c := by rw [hptilde t, div_mul_cancel₀ _ hg_ne]
  rw [coevolvingAllenCahnRhs_def, scatteringRhs_def, scatteringOp_def, scatteringRate_def,
    hp_eq, hg_eq, hpt]
  field_simp [hg_ne]
  ring

/-- Constant states $p \equiv a$ reduce `coevolvingAllenCahnRhs` to the cubic reaction term. -/
theorem coevolvingAllenCahnRhs_const (ω : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (a χ c : ℝ) :
    coevolvingAllenCahnRhs ω P g (fun _ ↦ a) χ c =
      ternaryRate ω g c * (a * (1 - a) * (2 * a - 1)) := by
  rw [coevolvingAllenCahnRhs_def, allenCahnRhs_const, scatteringRhs_const, mul_zero, add_zero]

/-- Stationarity of $p_0 \equiv 0$ for `\label{coev_stat}`. -/
theorem coevolvingAllenCahnRhs_zero (ω : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (χ c : ℝ) :
    coevolvingAllenCahnRhs ω P g (fun _ ↦ 0) χ c = 0 := by
  rw [coevolvingAllenCahnRhs_const]; ring

/-- Stationarity of $p_1 \equiv 1$ for `\label{coev_stat}`. -/
theorem coevolvingAllenCahnRhs_one (ω : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (χ c : ℝ) :
    coevolvingAllenCahnRhs ω P g (fun _ ↦ 1) χ c = 0 := by
  rw [coevolvingAllenCahnRhs_const]; ring

/-- Stationarity of $p_2 \equiv 1/2$ for `\label{coev_stat}`. -/
theorem coevolvingAllenCahnRhs_half (ω : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (χ c : ℝ) :
    coevolvingAllenCahnRhs ω P g (fun _ ↦ 1 / 2) χ c = 0 := by
  rw [coevolvingAllenCahnRhs_const]; ring

/-! ### 2. Gateaux Derivative, Linearization, and Resolvent Equivalence (`B_λ`) -/

/-- Gateaux derivative of `coevolvingAllenCahnRhs` at $p$ in direction $k$. -/
theorem hasDerivAt_coevolvingAllenCahnRhs
    {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ} {g p k : ℝ → ℝ} {χ c : ℝ}
    (hp_meas : AEStronglyMeasurable p connLebMeasure)
    (hk_meas : AEStronglyMeasurable k connLebMeasure)
    (hωg_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure))
    (h_dom : Integrable (fun q : ℝ × ℝ ↦
      |ω c q.1 q.2 * g q.1 * g q.2| * (1 + |p q.1| + |k q.1|) * (1 + |p q.2| + |k q.2|))
      (connLebMeasure.prod connLebMeasure))
    (hP_int_p : IntegrableOn (fun c₁ ↦ normalizedTransitionKernel P g c c₁ * p c₁ * g c₁)
      connDomain volume)
    (hP_int_k : IntegrableOn (fun c₁ ↦ normalizedTransitionKernel P g c c₁ * k c₁ * g c₁)
      connDomain volume) :
    HasDerivAt (fun ε ↦ coevolvingAllenCahnRhs ω P g (fun x ↦ p x + ε * k x) χ c)
      (allenCahnDiffDeriv ω g p k c +
        ternaryRate ω g c * (-6 * (p c) ^ 2 + 6 * p c - 1) * k c +
        χ * scatteringRhs (normalizedTransitionKernel P g) g k c) 0 := by
  have h1 := hasDerivAt_allenCahnRhs hp_meas hk_meas hωg_meas h_dom
  have h_sc : ∀ ε : ℝ,
      scatteringRhs (normalizedTransitionKernel P g) g (fun x ↦ p x + ε * k x) c =
      scatteringRhs (normalizedTransitionKernel P g) g p c +
        ε * scatteringRhs (normalizedTransitionKernel P g) g k c := fun ε ↦ by
    rw [scatteringRhs_def, scatteringRhs_def, scatteringRhs_def, scatteringOp_def,
      scatteringOp_def, scatteringOp_def, scatteringRate_def]
    have heq : (fun c₁ ↦ normalizedTransitionKernel P g c c₁ * (p c₁ + ε * k c₁) * g c₁) =
        fun c₁ ↦ normalizedTransitionKernel P g c c₁ * p c₁ * g c₁ +
          ε * (normalizedTransitionKernel P g c c₁ * k c₁ * g c₁) := by ext c₁; ring
    rw [heq, integral_add hP_int_p (hP_int_k.const_mul ε), integral_const_mul]
    ring
  have h2 : HasDerivAt
      (fun ε ↦ χ * scatteringRhs (normalizedTransitionKernel P g) g (fun x ↦ p x + ε * k x) c)
      (χ * scatteringRhs (normalizedTransitionKernel P g) g k c) 0 := by
    have heq_fn :
        (fun ε ↦ χ * scatteringRhs (normalizedTransitionKernel P g) g
          (fun x ↦ p x + ε * k x) c) =
        fun ε ↦ χ * scatteringRhs (normalizedTransitionKernel P g) g p c +
          ε * (χ * scatteringRhs (normalizedTransitionKernel P g) g k c) := by
      ext ε; rw [h_sc ε]; ring
    rw [heq_fn]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (χ * scatteringRhs (normalizedTransitionKernel P g) g k c)).const_add
      (χ * scatteringRhs (normalizedTransitionKernel P g) g p c)
  convert h1.add h2 using 1
  ext ε
  simp [coevolvingAllenCahnRhs_def]

/-- Linearization of the co-evolving Allen-Cahn operator at $p_0 \equiv 0$ around a stationary
connectivity density $g^\infty$: $-\Gamma^\infty(c) k(c) + \chi \mathcal{T}_P k(c) - \chi k(c)$.
-/
theorem coevolvingAllenCahnLinearized_zero {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    {gInf k : ℝ → ℝ} {χ c : ℝ}
    (hg : gInf c ≠ 0) (hstat : ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c) :
    allenCahnDiffDeriv ω gInf (fun _ ↦ 0) k c +
      ternaryRate ω gInf c * (-6 * ((fun _ : ℝ ↦ (0 : ℝ)) c) ^ 2 +
        6 * (fun _ : ℝ ↦ (0 : ℝ)) c - 1) * k c +
      χ * scatteringRhs (normalizedTransitionKernel P gInf) gInf k c =
    -ternaryRate ω gInf c * k c + χ * coevolvingTransitionOp P gInf k c - χ * k c := by
  rw [allenCahnLinearized_zero, scatteringRhs_def, scatteringRate_def,
    ← coevolvingTransitionOp_def, ← transitionRate_def,
    transitionRate_eq_one_of_stationary hg hstat]
  ring

/-- Linearization of the co-evolving Allen-Cahn operator at $p_1 \equiv 1$ around a stationary
connectivity density $g^\infty$: $-\Gamma^\infty(c) k(c) + \chi \mathcal{T}_P k(c) - \chi k(c)$.
-/
theorem coevolvingAllenCahnLinearized_one {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    {gInf k : ℝ → ℝ} {χ c : ℝ}
    (hg : gInf c ≠ 0) (hstat : ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c) :
    allenCahnDiffDeriv ω gInf (fun _ ↦ 1) k c +
      ternaryRate ω gInf c * (-6 * ((fun _ : ℝ ↦ (1 : ℝ)) c) ^ 2 +
        6 * (fun _ : ℝ ↦ (1 : ℝ)) c - 1) * k c +
      χ * scatteringRhs (normalizedTransitionKernel P gInf) gInf k c =
    -ternaryRate ω gInf c * k c + χ * coevolvingTransitionOp P gInf k c - χ * k c := by
  rw [allenCahnLinearized_one, scatteringRhs_def, scatteringRate_def,
    ← coevolvingTransitionOp_def, ← transitionRate_def,
    transitionRate_eq_one_of_stationary hg hstat]
  ring

private lemma integrable_averagedKernel_of_prod {ω : ℝ → ℝ → ℝ → ℝ} {g k : ℝ → ℝ} {c : ℝ}
    (hk_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2 * k q.1)
      (connLebMeasure.prod connLebMeasure)) :
    IntegrableOn (fun c₁ ↦ averagedKernel ω g c c₁ * k c₁ * g c₁) connDomain volume := by
  have : SFinite connLebMeasure := by rw [connLebMeasure_def]; infer_instance
  have hleft := hk_int.integral_prod_left
  rw [connLebMeasure_def] at hleft
  refine hleft.congr (Filter.Eventually.of_forall fun c₁ ↦ ?_)
  dsimp only
  rw [averagedKernel_def, ← integral_mul_const, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_connDomain fun c₂ _ ↦ by ring

/-- Explicit evaluation of the co-evolving linearized operator at $\tilde{p}_2 \equiv 1/2$ around
a stationary connectivity density $g^\infty$ (`main.tex:770-771`). -/
theorem coevolvingAllenCahnLinearized_half
    {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ} {gInf k : ℝ → ℝ} {χ c : ℝ}
    (hω : Assumption1 ω) (hc : c ∈ connDomain)
    (hg : gInf c ≠ 0) (hstat : ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c)
    (hk_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * gInf q.1 * gInf q.2 * k q.1)
      (connLebMeasure.prod connLebMeasure))
    (hΓ_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * gInf q.1 * gInf q.2)
      (connLebMeasure.prod connLebMeasure))
    (hP_int : IntegrableOn (fun c₁ ↦ normalizedTransitionKernel P gInf c c₁ * k c₁ * gInf c₁)
      connDomain volume) :
    allenCahnDiffDeriv ω gInf (fun _ ↦ 1 / 2) k c +
      (ternaryRate ω gInf c / 2) * k c + χ * coevolvingTransitionOp P gInf k c - χ * k c =
    (∫ c₁ in connDomain,
      (averagedKernel ω gInf c c₁ + χ * normalizedTransitionKernel P gInf c c₁) * k c₁ *
        gInf c₁) -
      (ternaryRate ω gInf c / 2 + χ * transitionRate P gInf c) * k c := by
  have hlin := allenCahnLinearized_half hω hc hk_int hΓ_int
  norm_num at hlin
  have hG_int := integrable_averagedKernel_of_prod hk_int
  have htr : transitionRate P gInf c = 1 := transitionRate_eq_one_of_stationary hg hstat
  have heq :
      (fun c₁ ↦ (averagedKernel ω gInf c c₁ + χ * normalizedTransitionKernel P gInf c c₁) *
        k c₁ * gInf c₁) =
      fun c₁ ↦ averagedKernel ω gInf c c₁ * k c₁ * gInf c₁ +
        χ * (normalizedTransitionKernel P gInf c c₁ * k c₁ * gInf c₁) := by ext c₁; ring
  rw [heq, integral_add hG_int (hP_int.const_mul χ), integral_const_mul,
    coevolvingTransitionOp_def, scatteringOp_def, htr]
  linarith

/-- Equivalence between the co-evolving linearized eigenvalue equation at $\tilde{p}_2 \equiv 1/2$
and the resolvent equation $k(c) = (\mathcal{B}_\lambda k)(c)$ (`main.tex:770-777`) whenever
$\lambda + \Gamma^\infty(c)/2 + \chi\Gamma_P^\infty(c) \ne 0$. -/
theorem coevolvingAllenCahnLinearized_half_eigenvalue_iff
    {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ} {gInf k : ℝ → ℝ} {χ lam c : ℝ}
    (hω : Assumption1 ω) (hc : c ∈ connDomain)
    (hg : gInf c ≠ 0) (hstat : ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c)
    (hk_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * gInf q.1 * gInf q.2 * k q.1)
      (connLebMeasure.prod connLebMeasure))
    (hΓ_int : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * gInf q.1 * gInf q.2)
      (connLebMeasure.prod connLebMeasure))
    (hP_int : IntegrableOn (fun c₁ ↦ normalizedTransitionKernel P gInf c c₁ * k c₁ * gInf c₁)
      connDomain volume)
    (hdenom : lam + ternaryRate ω gInf c / 2 + χ * transitionRate P gInf c ≠ 0) :
    allenCahnDiffDeriv ω gInf (fun _ ↦ 1 / 2) k c +
      (ternaryRate ω gInf c / 2) * k c + χ * coevolvingTransitionOp P gInf k c - χ * k c =
        lam * k c ↔
    k c = ∫ c₁ in connDomain, coevolvingResolventKernel ω P gInf χ lam c c₁ * k c₁ * gInf c₁ := by
  rw [coevolvingAllenCahnLinearized_half hω hc hg hstat hk_int hΓ_int hP_int]
  have h_res_int :
      (∫ c₁ in connDomain, coevolvingResolventKernel ω P gInf χ lam c c₁ * k c₁ * gInf c₁) =
        (∫ c₁ in connDomain,
          (averagedKernel ω gInf c c₁ + χ * normalizedTransitionKernel P gInf c c₁) * k c₁ *
            gInf c₁) /
          (lam + ternaryRate ω gInf c / 2 + χ * transitionRate P gInf c) := by
    rw [← integral_div]
    congr 1 with c₁
    rw [coevolvingResolventKernel_def]
    ring
  rw [h_res_int, eq_div_iff hdenom]
  constructor <;> intro h <;> linarith

/-! ### 3. $L^\infty$ Regularity of $\mathcal{B}_\lambda$ and Negative-Eigenvalue Exclusion -/

private lemma integral_connMeasure_coevolving {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g) (f : ℝ → ℝ) :
    (∫ x, f x ∂connMeasure g) = ∫ x in connDomain, f x * g x := by
  rw [connMeasure_def, integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← connLebMeasure_def]
  refine setIntegral_congr_fun measurableSet_connDomain fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hg.nonneg x hx), smul_eq_mul, mul_comm]

private lemma ae_connDomain_coevolving {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g) :
    ∀ᵐ c ∂connMeasure g, c ∈ connDomain := by
  have _ := hg
  rw [connMeasure_def, ae_withDensity_iff hg_meas.ennreal_ofReal, connLebMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc _
  exact hc

private lemma measurable_averagedKernel_coevolving {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g)
    (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2)) :
    Measurable (Function.uncurry (averagedKernel ω g)) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have h_eq : Function.uncurry (averagedKernel ω g) =
      fun p : ℝ × ℝ ↦ ∫ c₂, ω p.1 p.2 c₂ ∂connMeasure g := by
    ext ⟨c, c₁⟩
    exact (integral_connMeasure_coevolving hg hg_meas (fun c₂ ↦ ω c c₁ c₂)).symm
  rw [h_eq]
  exact (hω_meas.comp
    MeasurableEquiv.prodAssoc.measurable).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_normalizedTransitionKernel {P : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hP_meas : Measurable (Function.uncurry P)) :
    Measurable (Function.uncurry (normalizedTransitionKernel P g)) := by
  have h_eq : Function.uncurry (normalizedTransitionKernel P g) =
      fun p : ℝ × ℝ ↦ P p.1 p.2 / g p.1 := by
    ext ⟨c, c₁⟩; exact normalizedTransitionKernel_def P g c c₁
  rw [h_eq]
  exact hP_meas.div (hg_meas.comp measurable_fst)

private lemma transitionRate_nonneg_of_ass5 {P : ℝ → ℝ → ℝ} {gInf : ℝ → ℝ}
    (hg : IsConnectivityDensity gInf) (h5 : Assumption5 P gInf)
    {c : ℝ} (hc : c ∈ connDomain) :
    0 ≤ transitionRate P gInf c := by
  rw [transitionRate_def]
  exact setIntegral_nonneg measurableSet_connDomain fun c₁ hc₁ ↦
    mul_nonneg (h5.pos c hc c₁ hc₁).le (hg.nonneg c₁ hc₁)

/-- Essential boundedness of the kernel of $\mathcal{B}_\lambda$ in
$L^\infty(\mathbb{R}_+^2, \mu^\infty \times \mu^\infty)$ (`main.tex:795`) for $\lambda > 0$
and $\chi > 0$ under Assumptions 2 and 5. -/
theorem coevolvingResolventKernel_eLpNorm_top_lt_top
    {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ} {gInf : ℝ → ℝ} {χ lam : ℝ}
    (hg : IsConnectivityDensity gInf) (hg_meas : Measurable gInf)
    (hω : Assumption2 ω gInf) (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2))
    (h5 : Assumption5 P gInf) (hP_meas : Measurable (Function.uncurry P))
    (hχ : 0 < χ) (hlam : 0 < lam) :
    eLpNorm (Function.uncurry (coevolvingResolventKernel ω P gInf χ lam)) ⊤
      ((connMeasure gInf).prod (connMeasure gInf)) < ⊤ := by
  have : IsProbabilityMeasure (connMeasure gInf) := isProbabilityMeasure_connMeasure hg
  let μ₂ := (connMeasure gInf).prod (connMeasure gInf)
  have hG_meas := measurable_averagedKernel_coevolving hg hg_meas hω_meas
  have hPg_meas := measurable_normalizedTransitionKernel hg_meas hP_meas
  have hΓ_meas : Measurable (ternaryRate ω gInf) := by
    have h_eq : ternaryRate ω gInf = fun c ↦ ∫ c₁, Function.uncurry (averagedKernel ω gInf)
        (c, c₁) ∂connMeasure gInf := by
      ext c
      rw [ternaryRate_eq_integral_averagedKernel,
        ← integral_connMeasure_coevolving hg hg_meas (averagedKernel ω gInf c)]
      rfl
    rw [h_eq]
    exact hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hΓP_meas : Measurable (transitionRate P gInf) := by
    have h_eq : transitionRate P gInf =
        fun c ↦ ∫ c₁, Function.uncurry (normalizedTransitionKernel P gInf) (c, c₁)
          ∂connMeasure gInf := by
      ext c
      rw [transitionRate_def,
        ← integral_connMeasure_coevolving hg hg_meas (normalizedTransitionKernel P gInf c)]
      rfl
    rw [h_eq]
    exact hPg_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hker_meas : Measurable (Function.uncurry (coevolvingResolventKernel ω P gInf χ lam)) :=
    (hG_meas.add (measurable_const.mul hPg_meas)).div
      ((measurable_const.add ((hΓ_meas.comp measurable_fst).div_const 2)).add
        (measurable_const.mul (hΓP_meas.comp measurable_fst)))
  have hG_inf := averagedKernel_eLpNorm_top_lt_top hg hg_meas hω hω_meas
  have hnum_lt : eLpNorm (Function.uncurry (averagedKernel ω gInf) +
      χ • Function.uncurry (normalizedTransitionKernel P gInf)) ⊤ μ₂ < ⊤ := by
    refine lt_of_le_of_lt ((eLpNorm_add_le le_top).trans
      (add_le_add le_rfl eLpNorm_const_smul_le)) ?_
    exact ENNReal.add_lt_top.mpr ⟨hG_inf, ENNReal.mul_lt_top eNorm_lt_top h5.mem_Linf⟩
  set C := (eLpNorm (Function.uncurry (averagedKernel ω gInf) +
      χ • Function.uncurry (normalizedTransitionKernel P gInf)) ⊤ μ₂).toReal
  have hae_num : ∀ᵐ p : ℝ × ℝ ∂μ₂,
      ‖averagedKernel ω gInf p.1 p.2 + χ * normalizedTransitionKernel P gInf p.1 p.2‖ ≤ C := by
    have h1 := ae_le_eLpNormEssSup (μ := μ₂)
      (f := Function.uncurry (averagedKernel ω gInf) +
        χ • Function.uncurry (normalizedTransitionKernel P gInf))
    rw [← eLpNorm_exponent_top (hG_meas.add (hPg_meas.const_smul χ)).aestronglyMeasurable]
      at h1
    filter_upwards [h1] with p hp
    rw [Real.eNorm_eq_ofReal_abs] at hp
    exact (ENNReal.ofReal_le_iff_le_toReal hnum_lt.ne).mp hp
  have hae_dom : ∀ᵐ p : ℝ × ℝ ∂μ₂, p.1 ∈ connDomain :=
    Measure.quasiMeasurePreserving_fst.ae (ae_connDomain_coevolving hg hg_meas)
  rw [eLpNorm_exponent_top hker_meas.aestronglyMeasurable]
  refine (essSup_le_of_ae_le (ENNReal.ofReal (C / lam)) ?_).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hae_num, hae_dom] with p hnum hp1
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [Function.uncurry]
  rw [coevolvingResolventKernel_def]
  have hΓ_nn := ternaryRate_nonneg hg hω.toAssumption1 hp1
  have hΓP_nn := transitionRate_nonneg_of_ass5 hg h5 hp1
  have hden_ge : lam ≤ lam + ternaryRate ω gInf p.1 / 2 + χ * transitionRate P gInf p.1 := by
    nlinarith
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hlam hden_ge)]
  calc |averagedKernel ω gInf p.1 p.2 + χ * normalizedTransitionKernel P gInf p.1 p.2| /
        (lam + ternaryRate ω gInf p.1 / 2 + χ * transitionRate P gInf p.1)
      ≤ |averagedKernel ω gInf p.1 p.2 + χ * normalizedTransitionKernel P gInf p.1 p.2| / lam :=
        div_le_div_of_nonneg_left (abs_nonneg _) hlam hden_ge
    _ ≤ C / lam := div_le_div_of_nonneg_right hnum hlam.le

private lemma setIntegral_mul_density_pos_coevolving {a g : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (ha_pos : ∀ c ∈ connDomain, 0 < a c)
    (hint : IntegrableOn (fun c ↦ a c * g c) connDomain volume) :
    0 < ∫ c in connDomain, a c * g c := by
  have hnn : ∀ c ∈ connDomain, 0 ≤ a c * g c := fun c hc ↦
    mul_nonneg (ha_pos c hc).le (hg.nonneg c hc)
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_connDomain hnn) fun heq ↦ ?_
  have heq' : ∫ c, a c * g c ∂connLebMeasure = 0 := by rw [connLebMeasure_def]; exact heq.symm
  have hnn' : ∀ᵐ c ∂connLebMeasure, 0 ≤ a c * g c := by
    rw [connLebMeasure_def]; exact ae_restrict_of_forall_mem measurableSet_connDomain hnn
  have hint' : Integrable (fun c ↦ a c * g c) connLebMeasure := by
    rw [connLebMeasure_def]; exact hint
  rw [integral_eq_zero_iff_of_nonneg_ae hnn' hint'] at heq'
  have hg_zero : ∀ᵐ c ∂connLebMeasure, g c = 0 := by
    filter_upwards [heq', ae_restrict_mem measurableSet_connDomain] with c hmul hc
    exact (mul_eq_zero.mp hmul).resolve_left (ha_pos c hc).ne'
  have h_one := hg.integral_eq_one
  rw [← connLebMeasure_def, integral_eq_zero_of_ae hg_zero] at h_one
  norm_num at h_one

/-- Non-existence of negative eigenvalues $\lambda < 0$ for constant perturbations $k \equiv 1$
in the co-evolving eigenvalue equation (`main.tex:799-801`). -/
theorem coevolving_no_neg_eigenvalue_const_perturbation
    {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ} {gInf : ℝ → ℝ} {χ lam : ℝ}
    (hg : IsConnectivityDensity gInf) (hlam : lam < 0)
    (hΓ_pos : ∀ c ∈ connDomain, 0 < ternaryRate ω gInf c)
    (hdenom_pos : ∀ c ∈ connDomain,
      0 < lam + ternaryRate ω gInf c / 2 + χ * transitionRate P gInf c) :
    ∫ c in connDomain,
      ((ternaryRate ω gInf c + χ * transitionRate P gInf c) /
        (lam + ternaryRate ω gInf c / 2 + χ * transitionRate P gInf c)) * gInf c ≠ 1 := by
  let ratio : ℝ → ℝ := fun c ↦
    (ternaryRate ω gInf c + χ * transitionRate P gInf c) /
      (lam + ternaryRate ω gInf c / 2 + χ * transitionRate P gInf c)
  by_cases hint : IntegrableOn (fun c ↦ ratio c * gInf c) connDomain volume
  · intro heq
    have h_gt : ∀ c ∈ connDomain, 1 < ratio c := fun c hc ↦
      (one_lt_div (hdenom_pos c hc)).mpr (by linarith [hΓ_pos c hc])
    have h_diff_eq : (fun c ↦ (ratio c - 1) * gInf c) = fun c ↦ ratio c * gInf c - gInf c := by
      ext c; ring
    have h_diff_pos : 0 < ∫ c in connDomain, (ratio c - 1) * gInf c :=
      setIntegral_mul_density_pos_coevolving hg (fun c hc ↦ sub_pos.mpr (h_gt c hc))
        (by rw [h_diff_eq]; exact hint.sub hg.integrable)
    rw [h_diff_eq, integral_sub hint hg.integrable, heq, hg.integral_eq_one, sub_self]
      at h_diff_pos
    exact lt_irrefl 0 h_diff_pos
  · rw [integral_undef hint]; norm_num

/-! ### 4. Theorem 6 (`\label{thm_pos}`, Sec. 4.2) and Unconditional Witness -/

private lemma integrable_ternary_coevolving {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {M c : ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g)
    (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2))
    (hω_c : ∀ᵐ q : ℝ × ℝ ∂(connMeasure g).prod (connMeasure g), ‖ω c q.1 q.2‖ ≤ M) :
    Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have : SFinite connLebMeasure := by rw [connLebMeasure_def]; infer_instance
  have hg_int_leb : Integrable g connLebMeasure := by rw [connLebMeasure_def]; exact hg.integrable
  have h_meas_q : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure) :=
    (((hω_meas.comp (measurable_const.prodMk measurable_id)).mul
      (hg_meas.comp measurable_fst)).mul (hg_meas.comp measurable_snd)).aestronglyMeasurable
  have h_ae_c1 : ∀ᵐ c₁ ∂connLebMeasure, ENNReal.ofReal (g c₁) ≠ 0 → ∀ᵐ c₂ ∂connLebMeasure,
      ENNReal.ofReal (g c₂) ≠ 0 → ‖ω c c₁ c₂‖ ≤ M := by
    have h_iter := Measure.ae_ae_of_ae_prod hω_c
    rw [connMeasure_def, ae_withDensity_iff hg_meas.ennreal_ofReal] at h_iter
    exact h_iter.mono fun c₁ hc₁ hne1 ↦ by
      have h_in := hc₁ hne1; rwa [ae_withDensity_iff hg_meas.ennreal_ofReal] at h_in
  have h_slice : ∀ᵐ c₁ ∂connLebMeasure,
      Integrable (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂) connLebMeasure ∧
        (∫ c₂, ‖ω c c₁ c₂ * g c₁ * g c₂‖ ∂connLebMeasure) ≤ M * g c₁ := by
    filter_upwards [h_ae_c1, ae_restrict_mem measurableSet_connDomain] with c₁ hc₁ hc₁_dom
    by_cases hg1 : g c₁ = 0
    · simp [hg1]
    · have hg1_pos : 0 < g c₁ := lt_of_le_of_ne (hg.nonneg c₁ hc₁_dom) (Ne.symm hg1)
      have h_ib : ∀ᵐ c₂ ∂connLebMeasure, ‖ω c c₁ c₂ * g c₁ * g c₂‖ ≤ M * g c₁ * g c₂ := by
        filter_upwards [hc₁ (ENNReal.ofReal_pos.mpr hg1_pos).ne',
          ae_restrict_mem measurableSet_connDomain] with c₂ hc₂ hc₂_dom
        by_cases hg2 : g c₂ = 0
        · simp [hg2]
        · have hg2_pos : 0 < g c₂ := lt_of_le_of_ne (hg.nonneg c₂ hc₂_dom) (Ne.symm hg2)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hg1_pos, abs_of_pos hg2_pos]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hc₂ (ENNReal.ofReal_pos.mpr hg2_pos).ne') hg1_pos.le) hg2_pos.le
      have h_si : Integrable (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂) connLebMeasure :=
        (hg_int_leb.const_mul (M * g c₁)).mono'
          ((((hω_meas.comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id))).mul measurable_const).mul
              hg_meas).aestronglyMeasurable) (h_ib.mono fun c₂ h ↦ by simpa [mul_assoc] using h)
      refine ⟨h_si, (integral_mono_ae h_si.norm (hg_int_leb.const_mul (M * g c₁))
        (h_ib.mono fun c₂ h ↦ by simpa [mul_assoc] using h)).trans_eq
        (by rw [integral_const_mul, connLebMeasure_def, hg.integral_eq_one, mul_one])⟩
  refine (integrable_prod_iff h_meas_q).mpr ⟨h_slice.mono fun _ h ↦ h.1, (hg_int_leb.const_mul
    M).mono' h_meas_q.norm.integral_prod_right' (h_slice.mono fun c₁ hc₁ ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hc₁.2

/-- **Theorem 6 (`\label{thm_pos}`, Section 4.2, `main.tex:804-808`)**: Let $\omega$ satisfy
Assumptions 1 and 2 (`Assumption2 ω gInf`), let $P$ satisfy Assumption 5 (`Assumption5 P gInf`)
around a positive stationary connectivity density $g^\infty$ ($\int_{\mathbb{R}_+} P(c \mid c_*)
g^\infty(c_*)\,\mathrm{d}c_* = g^\infty(c)$, hence $\Gamma_P^\infty \equiv 1$), and let
$\chi > 0$. Because $\chi \Gamma_P^\infty \equiv \chi > 0$ provides a uniform lower bound on the
resolvent denominator even if $\inf_c \Gamma^\infty(c) = 0$, the co-evolving linearized operator
$\mathcal{D}'(\frac{1}{2}) + \frac{\Gamma^\infty}{2}\mathrm{Id} + \chi \mathcal{T}_P - \chi
\mathrm{Id}$ admits a strictly positive eigenvalue $\lambda > 0$ with a measurable,
$\mu^\infty$-a.e. strictly positive eigenfunction $k$ ($\int_{\mathbb{R}_+} k(c)
g^\infty(c)\,\mathrm{d}c = 1$), so the coexistence equilibrium $\tilde{p}_2 = \frac{1}{2}$ of
`\label{coev_allen_cahn}` is linearly unstable.

*(Note: Theorem 6 in `main.tex:804-808` mentions $B$ satisfying Assumption 3, though $B$ does not
appear in `\eqref{coev_allen_cahn}` or `\eqref{def_TP}`; no unused `B` hypothesis is needed.)* -/
theorem coevolving_allenCahn_half_has_pos_eigenvalue
    {ω : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ} {gInf : ℝ → ℝ} {χ : ℝ}
    (hg : IsConnectivityDensity gInf) (hg_meas : Measurable gInf)
    (hg_pos : ∀ c ∈ connDomain, 0 < gInf c)
    (hstat : ∀ c ∈ connDomain, ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c)
    (hω : Assumption2 ω gInf) (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2))
    (h5 : Assumption5 P gInf) (hP_meas : Measurable (Function.uncurry P))
    (hχ : 0 < χ) :
    ∃ (lam : ℝ) (k : ℝ → ℝ),
      0 < lam ∧ Measurable k ∧ (∀ᵐ c ∂connMeasure gInf, 0 < k c) ∧
      (∫ c in connDomain, k c * gInf c = 1) ∧
      (∀ᵐ c ∂connMeasure gInf,
        allenCahnDiffDeriv ω gInf (fun _ ↦ 1 / 2) k c +
          (ternaryRate ω gInf c / 2) * k c +
          χ * coevolvingTransitionOp P gInf k c - χ * k c = lam * k c) := by
  classical
  have : IsProbabilityMeasure (connMeasure gInf) := isProbabilityMeasure_connMeasure hg
  have : SFinite connLebMeasure := by rw [connLebMeasure_def]; infer_instance
  let μ := connMeasure gInf
  let μ₂ := μ.prod μ
  set M_ω := (eLpNorm (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) ⊤ (μ.prod μ₂)).toReal
  set M_P := (eLpNorm (Function.uncurry (normalizedTransitionKernel P gInf)) ⊤ μ₂).toReal
  let B₀ : ℝ := M_ω + χ * M_P + χ + 1
  have hMω_nn : 0 ≤ M_ω := ENNReal.toReal_nonneg
  have hMP_nn : 0 ≤ M_P := ENNReal.toReal_nonneg
  have hG_meas := measurable_averagedKernel_coevolving hg hg_meas hω_meas
  have hPg_meas := measurable_normalizedTransitionKernel hg_meas hP_meas
  let K₀ : ℝ → ℝ → ℝ := fun c c₁ ↦
    averagedKernel ω gInf c c₁ + χ * normalizedTransitionKernel P gInf c c₁
  have hK₀_meas : Measurable (Function.uncurry K₀) :=
    hG_meas.add (measurable_const.mul hPg_meas)
  have hΓ_meas : Measurable (ternaryRate ω gInf) := by
    have h_eq : ternaryRate ω gInf = fun c ↦ ∫ c₁, Function.uncurry (averagedKernel ω gInf)
        (c, c₁) ∂μ := by
      ext c
      rw [ternaryRate_eq_integral_averagedKernel,
        ← integral_connMeasure_coevolving hg hg_meas (averagedKernel ω gInf c)]
      rfl
    rw [h_eq]
    exact hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  have h_ae3 : ∀ᵐ q : ℝ × ℝ × ℝ ∂(μ.prod μ₂), ‖ω q.1 q.2.1 q.2.2‖ ≤ M_ω := by
    have h1 := ae_le_eLpNormEssSup (f := fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) (μ := μ.prod μ₂)
    rw [← eLpNorm_exponent_top hω_meas.aestronglyMeasurable] at h1
    filter_upwards [h1] with q hq
    rw [Real.eNorm_eq_ofReal_abs] at hq
    exact (ENNReal.ofReal_le_iff_le_toReal hω.mem_Linf.ne).mp hq
  have h_aeP : ∀ᵐ p : ℝ × ℝ ∂μ₂, ‖normalizedTransitionKernel P gInf p.1 p.2‖ ≤ M_P := by
    have h1 := ae_le_eLpNormEssSup
      (f := Function.uncurry (normalizedTransitionKernel P gInf)) (μ := μ₂)
    rw [← eLpNorm_exponent_top hPg_meas.aestronglyMeasurable] at h1
    filter_upwards [h1] with p hp
    rw [Real.eNorm_eq_ofReal_abs] at hp
    exact (ENNReal.ofReal_le_iff_le_toReal h5.mem_Linf.ne).mp hp
  have hae_dom := ae_connDomain_coevolving hg hg_meas
  have hG_ae_bounds : ∀ᵐ c ∂μ, ∀ᵐ c₁ ∂μ,
      0 < averagedKernel ω gInf c c₁ ∧ averagedKernel ω gInf c c₁ ≤ M_ω := by
    filter_upwards [hae_dom, Measure.ae_ae_of_ae_prod h_ae3] with c hc h_c
    filter_upwards [hae_dom, Measure.ae_ae_of_ae_prod h_c] with c₁ hc₁ h_cc₁
    have h_int_c₂ : Integrable (fun c₂ ↦ ω c c₁ c₂) μ := (integrable_const M_ω).mono'
      (hω_meas.comp (measurable_const.prodMk (measurable_const.prodMk
        measurable_id))).aestronglyMeasurable h_cc₁
    rw [averagedKernel_def, ← integral_connMeasure_coevolving hg hg_meas]
    exact ⟨integral_pos_of_ae_pos (by simp)
        (hae_dom.mono fun c₂ hc₂ ↦ hω.pos c hc c₁ hc₁ c₂ hc₂) h_int_c₂,
      (le_abs_self _).trans ((norm_integral_le_of_norm_le_const h_cc₁).trans_eq
        (by simp [probReal_univ]))⟩
  have hK_ae_bounds : ∀ᵐ c ∂μ, ∀ᵐ c₁ ∂μ,
      (0 < averagedKernel ω gInf c c₁ ∧ averagedKernel ω gInf c c₁ ≤ M_ω) ∧
      (0 < normalizedTransitionKernel P gInf c c₁ ∧
        normalizedTransitionKernel P gInf c c₁ ≤ M_P) := by
    filter_upwards [hae_dom, hG_ae_bounds, Measure.ae_ae_of_ae_prod h_aeP] with c hc hGc hPc
    filter_upwards [hae_dom, hGc, hPc] with c₁ hc₁ hGc₁ hPc₁
    have hPpos := h5.pos c hc c₁ hc₁
    exact ⟨hGc₁, hPpos, (le_abs_self _).trans ((Real.norm_of_nonneg hPpos.le).symm ▸ hPc₁)⟩
  let goodK : Set (ℝ × ℝ) :=
    {p | (0 < Function.uncurry (averagedKernel ω gInf) p ∧
        Function.uncurry (averagedKernel ω gInf) p ≤ M_ω) ∧
      (0 < Function.uncurry (normalizedTransitionKernel P gInf) p ∧
        Function.uncurry (normalizedTransitionKernel P gInf) p ≤ M_P)}
  have hgoodK_meas : MeasurableSet goodK :=
    ((measurableSet_lt measurable_const hG_meas).inter
      (measurableSet_le hG_meas measurable_const)).inter
      ((measurableSet_lt measurable_const hPg_meas).inter
        (measurableSet_le hPg_meas measurable_const))
  let indK : ℝ → ℝ → ℝ := fun c c₁ ↦ if (c, c₁) ∈ goodK then 0 else 1
  have hindK_meas : Measurable (Function.uncurry indK) :=
    Measurable.ite hgoodK_meas measurable_const measurable_const
  let I_exc : ℝ → ℝ := fun c ↦ ∫ c₁, indK c c₁ ∂μ
  have hI_exc_zero_iff : ∀ c, I_exc c = 0 ↔ ∀ᵐ c₁ ∂μ, (c, c₁) ∈ goodK := fun c ↦ by
    have h_int : Integrable (indK c) μ := (integrable_const (1 : ℝ)).mono'
      (hindK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun c₁ ↦ by dsimp only [indK]; split_ifs <;> simp)
    rw [show I_exc c = ∫ c₁, indK c c₁ ∂μ from rfl, integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun c₁ ↦ by dsimp only [indK]; split_ifs <;> norm_num) h_int]
    refine ⟨fun h ↦ h.mono fun c₁ hc₁ ↦ ?_, fun h ↦ h.mono fun c₁ hc₁ ↦ ?_⟩
    · by_contra hnot; simp only [indK, hnot, ↓reduceIte] at hc₁; norm_num at hc₁
    · simp only [indK, hc₁, ↓reduceIte, Pi.zero_apply]
  let S₁ : Set ℝ := connDomain ∩ {c | I_exc c = 0}
  have hS₁_meas : MeasurableSet S₁ := measurableSet_connDomain.inter
    (measurableSet_eq_fun hindK_meas.stronglyMeasurable.integral_prod_right'.measurable
      measurable_const)
  have hS₁_ae : ∀ᵐ c ∂μ, c ∈ S₁ := by
    filter_upwards [hae_dom, hK_ae_bounds] with c hc hKc
    exact ⟨hc, (hI_exc_zero_iff c).mpr hKc⟩
  have hS₁_good : ∀ c ∈ S₁, ∀ᵐ c₁ ∂μ, (c, c₁) ∈ goodK := fun c hc ↦
    (hI_exc_zero_iff c).mp hc.2
  have hΓ_S₁_pos : ∀ c ∈ S₁, 0 < ternaryRate ω gInf c := fun c hc ↦ by
    have hG_int_c : Integrable (averagedKernel ω gInf c) μ :=
      (integrable_const M_ω).mono'
        (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((hS₁_good c hc).mono fun c₁ hgood ↦ by
          have hgoodG : 0 < averagedKernel ω gInf c c₁ ∧
              averagedKernel ω gInf c c₁ ≤ M_ω := hgood.1
          rw [Real.norm_of_nonneg hgoodG.1.le]; exact hgoodG.2)
    rw [ternaryRate_eq_integral_averagedKernel, ← integral_connMeasure_coevolving hg hg_meas]
    exact integral_pos_of_ae_pos (by simp) ((hS₁_good c hc).mono fun c₁ hgood ↦ hgood.1.1)
      hG_int_c
  have hΓ_S₁_le : ∀ c ∈ S₁, ternaryRate ω gInf c ≤ M_ω := fun c hc ↦ by
    have hG_int_c : Integrable (averagedKernel ω gInf c) μ :=
      (integrable_const M_ω).mono'
        (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((hS₁_good c hc).mono fun c₁ hgood ↦ by
          have hgoodG : 0 < averagedKernel ω gInf c c₁ ∧
              averagedKernel ω gInf c c₁ ≤ M_ω := hgood.1
          rw [Real.norm_of_nonneg hgoodG.1.le]; exact hgoodG.2)
    rw [ternaryRate_eq_integral_averagedKernel, ← integral_connMeasure_coevolving hg hg_meas]
    exact (integral_mono_ae hG_int_c (integrable_const M_ω)
      ((hS₁_good c hc).mono fun _ h ↦ h.1.2)).trans_eq (by simp [integral_const, probReal_univ])
  let K_mod : ℝ → ℝ → ℝ := fun c c₁ ↦
    if c ∈ S₁ ∧ c₁ ∈ S₁ ∧ (c, c₁) ∈ goodK then K₀ c c₁ else χ + 1
  have hK_mod_meas : Measurable (Function.uncurry K_mod) := Measurable.ite
    ((measurable_fst hS₁_meas).inter ((measurable_snd hS₁_meas).inter hgoodK_meas))
    hK₀_meas measurable_const
  have hK_mod_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K_mod c c₁ := fun c _ c₁ _ ↦ by
    dsimp only [K_mod]; split_ifs with h
    · exact add_pos h.2.2.1.1 (mul_pos hχ h.2.2.2.1)
    · linarith
  have hK_mod_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K_mod c c₁ ≤ B₀ := fun c _ c₁ _ ↦ by
    dsimp only [K_mod]; split_ifs with h
    · have hgoodG : 0 < averagedKernel ω gInf c c₁ ∧
          averagedKernel ω gInf c c₁ ≤ M_ω := h.2.2.1
      have hgoodP : 0 < normalizedTransitionKernel P gInf c c₁ ∧
          normalizedTransitionKernel P gInf c c₁ ≤ M_P := h.2.2.2
      have h1 : K₀ c c₁ ≤ M_ω + χ * M_P := by
        dsimp only [K₀]; linarith [hgoodG.2, mul_le_mul_of_nonneg_left hgoodP.2 hχ.le]
      dsimp only [B₀]; linarith
    · dsimp only [B₀]; linarith [mul_nonneg hχ.le hMP_nn]
  let D_mod : ℝ → ℝ := fun c ↦ if c ∈ S₁ then ternaryRate ω gInf c / 2 + χ else χ
  have hD_mod_pos : ∀ c ∈ connDomain, 0 < D_mod c := fun c _ ↦ by
    dsimp only [D_mod]; split_ifs with h
    · linarith [hΓ_S₁_pos c h]
    · exact hχ
  have hD_mod_bdd : ∀ c ∈ connDomain, D_mod c ≤ B₀ := fun c _ ↦ by
    dsimp only [D_mod]; split_ifs with h
    · have hle := hΓ_S₁_le c h
      dsimp only [B₀]
      linarith [mul_nonneg hχ.le hMP_nn]
    · dsimp only [B₀]; linarith [mul_nonneg hχ.le hMP_nn]
  have hD_mod_ge : ∀ c ∈ connDomain, χ ≤ D_mod c := fun c _ ↦ by
    dsimp only [D_mod]; split_ifs with h
    · linarith [hΓ_S₁_pos c h]
    · rfl
  have hK_mod_ae_eq : ∀ c ∈ S₁, K_mod c =ᵐ[μ] K₀ c := fun c hc ↦
    hS₁_ae.mp ((hS₁_good c hc).mono fun c₁ hgood hc₁ ↦ by
      dsimp only [K_mod]; simp only [hc, hc₁, hgood, and_self, ↓reduceIte])
  have hR_mod_gt : ∀ c ∈ connDomain, D_mod c < ∫ c₁ in connDomain, K_mod c c₁ * gInf c₁ :=
    fun c _ ↦ by
      dsimp only [D_mod]; split_ifs with hc
      · rw [← integral_connMeasure_coevolving hg hg_meas (K_mod c),
          integral_congr_ae (hK_mod_ae_eq c hc)]
        have hG_int_c : Integrable (averagedKernel ω gInf c) μ :=
          (integrable_const M_ω).mono'
            (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            ((hS₁_good c hc).mono fun c₁ hgood ↦ by
              have hgoodG : 0 < averagedKernel ω gInf c c₁ ∧
                  averagedKernel ω gInf c c₁ ≤ M_ω := hgood.1
              rw [Real.norm_of_nonneg hgoodG.1.le]; exact hgoodG.2)
        have hP_int_c : Integrable (normalizedTransitionKernel P gInf c) μ :=
          (integrable_const M_P).mono'
            (hPg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            ((hS₁_good c hc).mono fun c₁ hgood ↦ by
              have hgoodP : 0 < normalizedTransitionKernel P gInf c c₁ ∧
                  normalizedTransitionKernel P gInf c c₁ ≤ M_P := hgood.2
              rw [Real.norm_of_nonneg hgoodP.1.le]; exact hgoodP.2)
        have hK₀_eq : (∫ c₁, K₀ c c₁ ∂μ) =
            (∫ c₁, averagedKernel ω gInf c c₁ ∂μ) +
              χ * ∫ c₁, normalizedTransitionKernel P gInf c c₁ ∂μ := by
          change (∫ c₁, averagedKernel ω gInf c c₁ +
              χ * normalizedTransitionKernel P gInf c c₁ ∂μ) = _
          rw [integral_add hG_int_c (hP_int_c.const_mul χ), integral_const_mul]
        rw [hK₀_eq, integral_connMeasure_coevolving hg hg_meas,
          integral_connMeasure_coevolving hg hg_meas, ← ternaryRate_eq_integral_averagedKernel,
          ← transitionRate_def, transitionRate_eq_one_of_stationary (hg_pos c hc.1).ne'
            (hstat c hc.1)]
        linarith [hΓ_S₁_pos c hc]
      · rw [show K_mod c = fun _ ↦ χ + 1 from by ext c₁; dsimp only [K_mod]; simp [hc]]
        simp only [integral_const_mul, hg.integral_eq_one, mul_one]
        linarith
  obtain ⟨lam, k, hlam_pos, hk_meas, hk_pos, hk_int1, hk_eig⟩ :=
    exists_pos_eigenvalue_resolvent_eq_one hg hg_meas hK_mod_meas hK_mod_pos hK_mod_bdd
      (Measurable.ite hS₁_meas ((hΓ_meas.div_const 2).add measurable_const) measurable_const)
      hD_mod_pos hD_mod_bdd hχ hD_mod_ge hR_mod_gt
  have hk_int := integrable_of_integral_eq_one
    (by rw [integral_connMeasure_coevolving hg hg_meas]; exact hk_int1)
  have hk_nn : 0 ≤ᵐ[μ] k := hk_pos.mono fun _ h ↦ le_of_lt h
  have hk_bdd_ae : ∀ᵐ c ∂μ, k c ≤ B₀ / lam := by
    filter_upwards [hk_eig, hS₁_ae, hk_pos] with c hce hc _
    have h_bd : ∀ᵐ c₁ ∂μ, K_mod c c₁ * k c₁ ≤ B₀ * k c₁ :=
      hae_dom.mp (hk_nn.mono fun c₁ hkc₁ hc₁ ↦
        mul_le_mul_of_nonneg_right (hK_mod_bdd c hc.1 c₁ hc₁) hkc₁)
    have h_int_le : (∫ c₁ in connDomain, K_mod c c₁ * k c₁ * gInf c₁) ≤ B₀ := by
      rw [← integral_connMeasure_coevolving hg hg_meas (fun c₁ ↦ K_mod c c₁ * k c₁)]
      refine (integral_mono_ae ((hk_int.const_mul B₀).mono' ((hK_mod_meas.comp
        (measurable_const.prodMk measurable_id)).mul hk_meas).aestronglyMeasurable ?_)
        (hk_int.const_mul B₀) h_bd).trans_eq (by rw [integral_const_mul,
        integral_connMeasure_coevolving hg hg_meas, hk_int1, mul_one])
      filter_upwards [hae_dom, hk_nn] with c₁ hc₁ hkc₁
      dsimp only [Pi.mul_apply, Function.comp_def, Function.uncurry_def, id_eq]
      rw [Real.norm_of_nonneg (mul_nonneg (hK_mod_pos c hc.1 c₁ hc₁).le hkc₁)]
      exact mul_le_mul_of_nonneg_right (hK_mod_bdd c hc.1 c₁ hc₁) hkc₁
    have hce' : ∫ c₁ in connDomain, K_mod c c₁ * k c₁ * gInf c₁ = (lam + D_mod c) * k c := hce
    exact (le_div_iff₀' hlam_pos).mpr (by nlinarith [hD_mod_pos c hc.1, hce' ▸ h_int_le])
  let k_mod : ℝ → ℝ := fun c ↦ if c ∈ S₁ ∧ 0 ≤ k c ∧ k c ≤ B₀ / lam then k c else 0
  have hk_mod_meas : Measurable k_mod := Measurable.ite (hS₁_meas.inter ((measurableSet_le
    measurable_const hk_meas).inter (measurableSet_le hk_meas measurable_const)))
    hk_meas measurable_const
  have hk_mod_ae : k_mod =ᵐ[μ] k := hS₁_ae.mp (hk_nn.mp (hk_bdd_ae.mono fun c hkb hkn hc ↦ by
    simp only [Pi.zero_apply] at hkn; dsimp only [k_mod]; simp only [hc, hkn, hkb, and_self,
      ↓reduceIte]))
  refine ⟨lam, k_mod, hlam_pos, hk_mod_meas, hk_mod_ae.mp (hk_pos.mono fun _ h heq ↦
    heq.symm ▸ h), ?_, ?_⟩
  · rw [← integral_connMeasure_coevolving hg hg_meas,
      integral_congr_ae (hk_mod_ae.mono fun _ hc ↦ by rw [hc]),
      integral_connMeasure_coevolving hg hg_meas]; exact hk_int1
  filter_upwards [hk_eig, hk_mod_ae, hS₁_ae, Measure.ae_ae_of_ae_prod h_ae3] with c hce hkc hc
    hω_c
  have hΓ_int := integrable_ternary_coevolving hg hg_meas hω_meas hω_c
  have hk_int_prod : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * gInf q.1 * gInf q.2 * k_mod q.1)
      (connLebMeasure.prod connLebMeasure) := by
    refine (hΓ_int.norm.mul_const (B₀ / lam)).mono' (hΓ_int.aestronglyMeasurable.mul
      (hk_mod_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)) (Filter.Eventually.of_forall fun q ↦ ?_)
    have hk_nn' : 0 ≤ k_mod q.1 := by dsimp only [k_mod]; split_ifs with h <;> [exact h.2.1; rfl]
    have hk_le' : k_mod q.1 ≤ B₀ / lam := by
      dsimp only [k_mod]; split_ifs with h <;> [exact h.2.2; positivity]
    rw [norm_mul, Real.norm_of_nonneg hk_nn']
    exact mul_le_mul_of_nonneg_left hk_le' (norm_nonneg _)
  have hP_int_k : IntegrableOn (fun c₁ ↦ normalizedTransitionKernel P gInf c c₁ * k_mod c₁ *
      gInf c₁) connDomain volume := by
    dsimp only [IntegrableOn]
    rw [← connLebMeasure_def]
    have h_meas : AEStronglyMeasurable (fun c₁ ↦ normalizedTransitionKernel P gInf c c₁ *
        k_mod c₁ * gInf c₁) connLebMeasure :=
      (((hPg_meas.comp (measurable_const.prodMk measurable_id)).mul hk_mod_meas).mul
        hg_meas).aestronglyMeasurable
    have h_dom : Integrable (fun c₁ ↦ M_P * (B₀ / lam) * gInf c₁) connLebMeasure := by
      rw [connLebMeasure_def]; exact hg.integrable.const_mul _
    refine h_dom.mono' h_meas ?_
    have hae_leb : ∀ᵐ c₁ ∂connLebMeasure, (c, c₁) ∈ goodK := by
      have hae_m : ∀ᵐ c₁ ∂connMeasure gInf, (c, c₁) ∈ goodK := hS₁_good c hc
      rw [connMeasure_def, ae_withDensity_iff hg_meas.ennreal_ofReal] at hae_m
      filter_upwards [hae_m, ae_restrict_mem measurableSet_connDomain] with c₁ hc₁ hdom
      exact hc₁ (ENNReal.ofReal_pos.mpr (hg_pos c₁ hdom)).ne'
    filter_upwards [hae_leb, ae_restrict_mem measurableSet_connDomain] with c₁ hgood hc₁
    have hk_nn' : 0 ≤ k_mod c₁ := by dsimp only [k_mod]; split_ifs with h <;> [exact h.2.1; rfl]
    have hk_le' : k_mod c₁ ≤ B₀ / lam := by
      dsimp only [k_mod]; split_ifs with h <;> [exact h.2.2; positivity]
    have hgoodP : 0 < normalizedTransitionKernel P gInf c c₁ ∧
        normalizedTransitionKernel P gInf c c₁ ≤ M_P := hgood.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hgoodP.1.le, abs_of_nonneg hk_nn',
      abs_of_pos (hg_pos c₁ hc₁)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hgoodP.2 hk_le' hk_nn' hMP_nn)
      (hg_pos c₁ hc₁).le
  have h_lin := coevolvingAllenCahnLinearized_half (χ := χ) hω.toAssumption1 hc.1
    (hg_pos c hc.1).ne' (hstat c hc.1) hk_int_prod hΓ_int hP_int_k
  have hK_int_eq : (∫ c₁ in connDomain,
      (averagedKernel ω gInf c c₁ + χ * normalizedTransitionKernel P gInf c c₁) * k_mod c₁ *
        gInf c₁) =
      ∫ c₁ in connDomain, K_mod c c₁ * k c₁ * gInf c₁ := by
    rw [← integral_connMeasure_coevolving hg hg_meas (fun c₁ ↦ K₀ c c₁ * k_mod c₁),
      ← integral_connMeasure_coevolving hg hg_meas (fun c₁ ↦ K_mod c c₁ * k c₁)]
    exact integral_congr_ae ((hK_mod_ae_eq c hc).mp (hk_mod_ae.mono fun c₁ h2 h1 ↦ by
      dsimp only; rw [h1, h2]))
  have htr : transitionRate P gInf c = 1 :=
    transitionRate_eq_one_of_stationary (hg_pos c hc.1).ne' (hstat c hc.1)
  have hce' : ∫ c₁ in connDomain, K_mod c c₁ * k c₁ * gInf c₁ =
      (lam + ternaryRate ω gInf c / 2 + χ * 1) * k c := by
    rw [hce]
    have hc1 : c ∈ connDomain := hc.1
    have hc2 : I_exc c = 0 := hc.2
    simp only [hc1, hc2, and_self, ↓reduceIte, Pi.add_apply]
    ring
  rw [htr, hK_int_eq, hce', ← hkc] at h_lin
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 6** (`main.tex:804-808`,
`coevolving_allenCahn_half_has_pos_eigenvalue`) using $g^\infty(c) = e^{-c}$,
$P(c, c_*) = e^{-c}$ (stationary reset kernel with $P_g^\infty \equiv 1$), $\chi = 1$, and the
decaying ternary kernel $\omega(c, c_*, c_{**}) = e^{-(c + c_* + c_{**})}$. Notice that here
$\Gamma^\infty(c) = \frac{1}{4} e^{-c}$ satisfies $\inf_{c > 0} \Gamma^\infty(c) = 0$ (so the
non-co-evolving lower bound of Theorem 1 fails), yet co-evolving Theorem 6 still yields a
strictly positive eigenvalue $\lambda > 0$. -/
theorem witness_theorem6_coevolving_allenCahn :
    let gInf : ℝ → ℝ := fun c ↦ Real.exp (-c)
    let P : ℝ → ℝ → ℝ := fun c _ ↦ Real.exp (-c)
    let ω : ℝ → ℝ → ℝ → ℝ := fun c c₁ c₂ ↦ Real.exp (-(c + c₁ + c₂))
    IsConnectivityDensity gInf ∧
    (∀ c ∈ connDomain, ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c) ∧
    Assumption2 ω gInf ∧
    Assumption5 P gInf ∧
    (∀ γ₀ > 0, ∃ c ∈ connDomain, ternaryRate ω gInf c < γ₀) ∧
    ∃ (lam : ℝ) (k : ℝ → ℝ),
      0 < lam ∧ Measurable k ∧ (∀ᵐ c ∂connMeasure gInf, 0 < k c) ∧
      (∫ c in connDomain, k c * gInf c = 1) ∧
      (∀ᵐ c ∂connMeasure gInf,
        allenCahnDiffDeriv ω gInf (fun _ ↦ 1 / 2) k c +
          (ternaryRate ω gInf c / 2) * k c +
          (1 : ℝ) * coevolvingTransitionOp P gInf k c - (1 : ℝ) * k c = lam * k c) := by
  intro gInf P ω
  have hg : IsConnectivityDensity gInf :=
    ⟨fun _ _ ↦ (Real.exp_pos _).le, integrableOn_exp_neg_Ioi 0, integral_exp_neg_Ioi_zero⟩
  have hg_meas : Measurable gInf := (Real.continuous_exp.comp continuous_neg).measurable
  have hstat : ∀ c ∈ connDomain, ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c := fun c _ ↦ by
    change ∫ c₁ in connDomain, Real.exp (-c) * Real.exp (-c₁) = Real.exp (-c)
    rw [integral_const_mul, connDomain_def, integral_exp_neg_Ioi_zero, mul_one]
  have hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) :=
    (Real.continuous_exp.comp ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)).neg).measurable
  have : IsProbabilityMeasure (connMeasure gInf) := isProbabilityMeasure_connMeasure hg
  have hω : Assumption2 ω gInf := by
    refine ⟨⟨fun _ _ _ _ _ _ ↦ Real.exp_pos _, fun _ _ _ _ _ _ ↦ by
      dsimp only [ω]; ring_nf⟩, ?_⟩
    refine (eLpNorm_le_of_ae_bound hω_meas.aestronglyMeasurable (C := 1) ?_).trans_lt (by simp)
    have hae := ae_connDomain_coevolving hg hg_meas
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae hae,
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hae]
      with q h1 h2 h3
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have h1' : 0 < q.1 := h1
    have h2' : 0 < q.2.1 := h2
    have h3' : 0 < q.2.2 := h3
    linarith
  have hP_meas : Measurable (Function.uncurry P) :=
    (Real.continuous_exp.comp continuous_fst.neg).measurable
  have hPg : ∀ c c₁, normalizedTransitionKernel P gInf c c₁ = 1 := fun c _ ↦ by
    rw [normalizedTransitionKernel_def]; exact div_self (Real.exp_pos _).ne'
  have h5 : Assumption5 P gInf := by
    refine ⟨fun c _ c₁ _ ↦ by rw [hPg]; exact zero_lt_one, ?_⟩
    have hfun : Function.uncurry (normalizedTransitionKernel P gInf) = fun _ ↦ 1 := by
      ext p; exact hPg p.1 p.2
    rw [hfun]
    have hconst := eLpNorm_const (μ := (connMeasure gInf).prod (connMeasure gInf)) (p := ⊤)
      (1 : ℝ) ENNReal.top_ne_zero (NeZero.ne _)
    rw [hconst]
    exact ENNReal.mul_lt_top eNorm_lt_top (by simp)
  have hΓ_eq : ∀ c : ℝ, ternaryRate ω gInf c = (1 / 4 : ℝ) * Real.exp (-c) := fun c ↦ by
    rw [ternaryRate_def, connDomain_def]
    have hint2 : ∫ c₂ in Ioi (0 : ℝ), Real.exp (-2 * c₂) = 1 / 2 := by
      rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num
    have h_inner : ∀ c₁ : ℝ,
        (∫ c₂ in Ioi (0 : ℝ), ω c c₁ c₂ * gInf c₁ * gInf c₂) =
          (1 / 2 : ℝ) * Real.exp (-c) * Real.exp (-2 * c₁) := fun c₁ ↦ by
      have heq : (fun c₂ ↦ ω c c₁ c₂ * gInf c₁ * gInf c₂) =
          fun c₂ ↦ (Real.exp (-c) * Real.exp (-2 * c₁)) * Real.exp (-2 * c₂) := by
        ext c₂
        simp only [ω, gInf, ← Real.exp_add]
        congr 1; ring
      rw [heq, integral_const_mul, hint2]; ring
    simp_rw [h_inner, integral_const_mul, hint2]
    ring
  have hΓ_small : ∀ γ₀ > 0, ∃ c ∈ connDomain, ternaryRate ω gInf c < γ₀ := fun γ₀ hγ₀ ↦ by
    let c : ℝ := max 1 (-Real.log γ₀ + 1)
    refine ⟨c, ?_, ?_⟩
    · dsimp [c]; rw [connDomain_def, mem_Ioi]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · rw [hΓ_eq]
      have hc_ge : -Real.log γ₀ + 1 ≤ c := le_max_right _ _
      have hexp_lt : Real.exp (-c) < γ₀ := by
        calc Real.exp (-c) ≤ Real.exp (Real.log γ₀ - 1) := Real.exp_le_exp.mpr (by linarith)
          _ < Real.exp (Real.log γ₀) := Real.exp_lt_exp.mpr (by linarith)
          _ = γ₀ := Real.exp_log hγ₀
      linarith
  exact ⟨hg, hstat, hω, h5, hΓ_small,
    coevolving_allenCahn_half_has_pos_eigenvalue hg hg_meas (fun _ _ ↦ Real.exp_pos _) hstat
      hω hω_meas h5 hP_meas one_pos⟩

end Papers.arxiv_2407_03375
