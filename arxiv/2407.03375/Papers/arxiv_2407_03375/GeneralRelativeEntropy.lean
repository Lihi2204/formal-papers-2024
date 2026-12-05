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
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2407_03375.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Scattering Operators and General Relative Entropy Dissipation

Formalization of Section 3.1 (up to `\label{lemma1}` / `\label{lemma.cons}`) and the first part
of the Appendix of Burger, Loy, and Rossi, *"Asymptotic and stability
analysis of kinetic models for opinion formation on networks: an Allen-Cahn approach"*
(`arXiv:2407.03375v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_03375.ochrombelBinarySum`,
  `Papers.arxiv_2407_03375.ochrombel_fraction_algebra`,
  `Papers.arxiv_2407_03375.scatteringRhs_eq_sub_integral`,
  `Papers.arxiv_2407_03375.ochrombel_boltzmann_to_scatteringRhs`:
  derivation of the linear scattering equation (`\label{och_eq}` to `\label{lin_eq}`) from the
  Ochrombel simplified binary model, and right eigenfunction $n \equiv 1$.
* `Papers.arxiv_2407_03375.IsNormalizedEigenpair`,
  `Papers.arxiv_2407_03375.isNormalizedEigenpair_one_of_symm`,
  `Papers.arxiv_2407_03375.scatteringOp_adjoint_symm`:
  normalization and $L^2(\mu)$-adjoint symmetry / micro-reversibility.
* `Papers.arxiv_2407_03375.relativeEntropy`,
  `Papers.arxiv_2407_03375.pointwise_relativeEntropy_deriv`,
  `Papers.arxiv_2407_03375.generalRelativeEntropy_hasDerivAt_and_nonpos`,
  `Papers.arxiv_2407_03375.generalRelativeEntropy_hasDerivAt_of_bdd`,
  `Papers.arxiv_2407_03375.scattering_weightedMass_conserved_of_bdd`:
  pointwise and integrated General Relative Entropy dissipation and weighted mass conservation.
-/

@[expose] public section

namespace Papers.arxiv_2407_03375

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Measure-Theoretic Domination Helpers -/

/-- A function bounded on $\mathbb{R}_+$ is integrable against a connectivity density $g$. -/
lemma integrableOn_of_bound_mul_density {g f : ℝ → ℝ} {C : ℝ}
    (hg : IsConnectivityDensity g)
    (hf_meas : AEStronglyMeasurable f (volume.restrict connDomain))
    (hf_bdd : ∀ c ∈ connDomain, |f c| ≤ C) :
    IntegrableOn (fun c ↦ f c * g c) connDomain volume := by
  have hC : 0 ≤ C := (abs_nonneg (f 1)).trans (hf_bdd 1 zero_lt_one)
  refine Integrable.mono' (hg.integrable.const_mul C)
    (hf_meas.mul hg.integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg c hc)]
  exact mul_le_mul_of_nonneg_right (hf_bdd c hc) (hg.nonneg c hc)

/-- Product `m * n * f * g` is integrable on $\mathbb{R}_+$ when `m`, `n`, and `f` are bounded. -/
lemma integrableOn_mn_mul_density {g m n f : ℝ → ℝ} {M_m M_n M_f : ℝ}
    (hg : IsConnectivityDensity g)
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hf_meas : AEStronglyMeasurable f (volume.restrict connDomain))
    (hm_nn : ∀ c ∈ connDomain, 0 ≤ m c) (hm_bdd : ∀ c ∈ connDomain, m c ≤ M_m)
    (hn_nn : ∀ c ∈ connDomain, 0 ≤ n c) (hn_bdd : ∀ c ∈ connDomain, n c ≤ M_n)
    (hf_bdd : ∀ c ∈ connDomain, |f c| ≤ M_f) :
    IntegrableOn (fun c ↦ m c * n c * f c * g c) connDomain volume := by
  have hMm0 : 0 ≤ M_m := (hm_nn 1 zero_lt_one).trans (hm_bdd 1 zero_lt_one)
  have hMn0 : 0 ≤ M_n := (hn_nn 1 zero_lt_one).trans (hn_bdd 1 zero_lt_one)
  refine integrableOn_of_bound_mul_density (C := M_m * M_n * M_f) hg
    ((hm_meas.mul hn_meas).mul hf_meas) fun c hc ↦ ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hm_nn c hc) (hn_nn c hc))]
  exact mul_le_mul (mul_le_mul (hm_bdd c hc) (hn_bdd c hc) (hn_nn c hc) hMm0)
    (hf_bdd c hc) (abs_nonneg _) (mul_nonneg hMm0 hMn0)

/-- A bounded bivariate kernel weighted by $g(c_1) g(c)$ is integrable on $\mathbb{R}_+^2$. -/
lemma integrable_prod_of_bound_mul_density {g : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hg : IsConnectivityDensity g)
    (hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hF_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, |F c c₁| ≤ C) :
    Integrable (Function.uncurry fun c c₁ ↦ F c c₁ * g c₁ * g c)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)) := by
  have hC : 0 ≤ C := (abs_nonneg (F 1 1)).trans (hF_bdd 1 zero_lt_one 1 zero_lt_one)
  let μ := volume.restrict connDomain
  have hgg : Integrable (fun p : ℝ × ℝ ↦ C * (g p.1 * g p.2)) (μ.prod μ) :=
    (hg.integrable.mul_prod hg.integrable).const_mul C
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun c c₁ ↦ F c c₁ * g c₁ * g c) (μ.prod μ) :=
    (hF_meas.mul hg.integrable.aestronglyMeasurable.comp_snd).mul
      hg.integrable.aestronglyMeasurable.comp_fst
  refine Integrable.mono' hgg hmeas ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ connDomain ∧ p.2 ∈ connDomain :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_connDomain.prod measurableSet_connDomain)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc
          filter_upwards [ae_restrict_mem measurableSet_connDomain] with c₁ hc₁
          exact ⟨hc, hc₁⟩)
  filter_upwards [hae] with p ⟨hp1, hp2⟩
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (hg.nonneg p.2 hp2), abs_of_nonneg (hg.nonneg p.1 hp1)]
  calc |F p.1 p.2| * g p.2 * g p.1
      ≤ C * g p.2 * g p.1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hF_bdd p.1 hp1 p.2 hp2) (hg.nonneg p.2 hp2))
          (hg.nonneg p.1 hp1)
    _ = C * (g p.1 * g p.2) := by ring

private lemma scatteringRhs_bound_of_bdd {B : ℝ → ℝ → ℝ} {g f : ℝ → ℝ} {M_B M_f : ℝ}
    (hg : IsConnectivityDensity g)
    (hB_meas_c : ∀ c ∈ connDomain, AEStronglyMeasurable (B c) (volume.restrict connDomain))
    (hB_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ B c c₁)
    (hB_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ ≤ M_B)
    (hf_meas : AEStronglyMeasurable f (volume.restrict connDomain))
    (hf_bdd : ∀ c ∈ connDomain, |f c| ≤ M_f)
    {c : ℝ} (hc : c ∈ connDomain) :
    |scatteringRhs B g f c| ≤ 2 * M_B * M_f := by
  have hM_B0 : 0 ≤ M_B := (hB_nonneg 1 zero_lt_one 1 zero_lt_one).trans
    (hB_bdd 1 zero_lt_one 1 zero_lt_one)
  have hM_f0 : 0 ≤ M_f := (abs_nonneg (f 1)).trans (hf_bdd 1 zero_lt_one)
  rw [scatteringRhs_def, scatteringOp_def, scatteringRate_def]
  have hi1 : IntegrableOn (fun c₁ ↦ B c c₁ * f c₁ * g c₁) connDomain volume :=
    integrableOn_of_bound_mul_density (C := M_B * M_f) hg ((hB_meas_c c hc).mul hf_meas)
      fun c₁ hc₁ ↦ by
        rw [abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁)]
        exact mul_le_mul (hB_bdd c hc c₁ hc₁) (hf_bdd c₁ hc₁) (abs_nonneg _) hM_B0
  have hi2 : IntegrableOn (fun c₁ ↦ B c c₁ * g c₁) connDomain volume :=
    integrableOn_of_bound_mul_density (C := M_B) hg (hB_meas_c c hc) fun c₁ hc₁ ↦ by
      rw [abs_of_nonneg (hB_nonneg c hc c₁ hc₁)]; exact hB_bdd c hc c₁ hc₁
  calc |(∫ c₁ in connDomain, B c c₁ * f c₁ * g c₁) -
        (∫ c₁ in connDomain, B c c₁ * g c₁) * f c|
      ≤ |∫ c₁ in connDomain, B c c₁ * f c₁ * g c₁| +
        |(∫ c₁ in connDomain, B c c₁ * g c₁) * f c| := abs_sub _ _
    _ ≤ (∫ c₁ in connDomain, (M_B * M_f) * g c₁) +
        (∫ c₁ in connDomain, M_B * g c₁) * M_f := by
        rw [abs_mul]
        refine add_le_add ?_ (mul_le_mul ?_ (hf_bdd c hc) (abs_nonneg _)
          (setIntegral_nonneg measurableSet_connDomain fun c₁ hc₁ ↦
            mul_nonneg hM_B0 (hg.nonneg c₁ hc₁)))
        · refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi1.norm
            (hg.integrable.const_mul (M_B * M_f)) measurableSet_connDomain fun c₁ hc₁ ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (hB_nonneg c hc c₁ hc₁), abs_of_nonneg (hg.nonneg c₁ hc₁)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hB_bdd c hc c₁ hc₁) (hf_bdd c₁ hc₁) (abs_nonneg _) hM_B0)
            (hg.nonneg c₁ hc₁)
        · refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi2.norm
            (hg.integrable.const_mul M_B) measurableSet_connDomain fun c₁ hc₁ ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hB_nonneg c hc c₁ hc₁), abs_of_nonneg (hg.nonneg c₁ hc₁)]
          exact mul_le_mul_of_nonneg_right (hB_bdd c hc c₁ hc₁) (hg.nonneg c₁ hc₁)
    _ = 2 * M_B * M_f := by
        rw [integral_const_mul, integral_const_mul, hg.integral_eq_one]; ring

/-! ### 1. Ochrombel Simplified Model: Derivation, Eigenfunctions, and Micro-Reversibility -/

/-- Discrete binary opinion-exchange sum over $(w, w_1) \in \{-1, 1\}^2$ for the observable
$\varphi(w) = (w + 1)/2$ applied to a binary kinetic state $(p, q)$. -/
noncomputable def ochrombelBinarySum (p q : ℝ → ℝ) (c c₁ : ℝ) : ℝ :=
  let φ : ℝ → ℝ := fun w ↦ (w + 1) / 2
  let f : ℝ → ℝ → ℝ := fun w x ↦ if w = 1 then p x else q x
  (φ 1 - φ 1) * f 1 c * f 1 c₁ + (φ (-1) - φ 1) * f 1 c * f (-1) c₁ +
    (φ 1 - φ (-1)) * f (-1) c * f 1 c₁ + (φ (-1) - φ (-1)) * f (-1) c * f (-1) c₁

/-- Evaluating `ochrombelBinarySum` yields the gain-loss difference
$p(c_1) q(c) - q(c_1) p(c)$. -/
lemma ochrombelBinarySum_eq (p q : ℝ → ℝ) (c c₁ : ℝ) :
    ochrombelBinarySum p q c c₁ = p c₁ * q c - q c₁ * p c := by
  unfold ochrombelBinarySum; dsimp only; norm_num; ring

/-- Algebraic cancellation in the conditional-fraction binary exchange term:
$\tilde{p}(c_1)(1 - \tilde{p}(c)) - (1 - \tilde{p}(c_1))\tilde{p}(c) = \tilde{p}(c_1) -
\tilde{p}(c)$. -/
lemma ochrombel_fraction_algebra (ptilde : ℝ → ℝ) (c c₁ : ℝ) :
    ptilde c₁ * (1 - ptilde c) - (1 - ptilde c₁) * ptilde c = ptilde c₁ - ptilde c := by ring

/-- Expressing the linear scattering right-hand side in difference form
$\int_{\mathbb{R}_+} B(c, c_1) (p(c_1) - p(c)) g(c_1)\,\mathrm{d}c_1$. -/
theorem scatteringRhs_eq_sub_integral {B : ℝ → ℝ → ℝ} {g p : ℝ → ℝ} {c : ℝ}
    (h_int₁ : IntegrableOn (fun c₁ ↦ B c c₁ * p c₁ * g c₁) connDomain volume)
    (h_int₂ : IntegrableOn (fun c₁ ↦ B c c₁ * g c₁) connDomain volume) :
    scatteringRhs B g p c = ∫ c₁ in connDomain, B c c₁ * (p c₁ - p c) * g c₁ := by
  rw [scatteringRhs_def, scatteringOp_def, scatteringRate_def]
  have h_int₃ : IntegrableOn (fun c₁ ↦ B c c₁ * p c * g c₁) connDomain volume := by
    have h_eq : (fun c₁ ↦ B c c₁ * p c * g c₁) = (fun c₁ ↦ p c * (B c c₁ * g c₁)) := by
      ext c₁; ring
    rw [h_eq]; exact h_int₂.const_mul (p c)
  have h_mul : (∫ c₁ in connDomain, B c c₁ * g c₁) * p c =
      ∫ c₁ in connDomain, B c c₁ * p c * g c₁ := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ by ring
  rw [h_mul, ← integral_sub h_int₁ h_int₃]
  refine setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ by ring

/-- Derivation of the linear scattering right-hand side (up to the binary factor $1/2$) from
the $c$-strong Ochrombel binary Boltzmann collision integral with $\varphi(w) = (w + 1)/2$. -/
theorem ochrombel_boltzmann_to_scatteringRhs {B : ℝ → ℝ → ℝ} {g p q ptilde qtilde : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ connDomain) (hg : g c ≠ 0)
    (hp : ∀ x ∈ connDomain, p x = ptilde x * g x)
    (hq : ∀ x ∈ connDomain, q x = qtilde x * g x)
    (hpq : ∀ x ∈ connDomain, ptilde x + qtilde x = 1)
    (h_int₁ : IntegrableOn (fun c₁ ↦ B c c₁ * ptilde c₁ * g c₁) connDomain volume)
    (h_int₂ : IntegrableOn (fun c₁ ↦ B c c₁ * g c₁) connDomain volume) :
    (1 / g c) * ((1 / 2 : ℝ) * ∫ c₁ in connDomain, B c c₁ * ochrombelBinarySum p q c c₁) =
      (1 / 2 : ℝ) * scatteringRhs B g ptilde c := by
  rw [scatteringRhs_eq_sub_integral h_int₁ h_int₂]
  have h_integrand :
      (∫ c₁ in connDomain, B c c₁ * ochrombelBinarySum p q c c₁) =
        g c * ∫ c₁ in connDomain, B c c₁ * (ptilde c₁ - ptilde c) * g c₁ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ hc₁ ↦ ?_
    rw [ochrombelBinarySum_eq, hp c₁ hc₁, hq c hc, hq c₁ hc₁, hp c hc]
    have hqc : qtilde c = 1 - ptilde c := by linarith [hpq c hc]
    have hqc₁ : qtilde c₁ = 1 - ptilde c₁ := by linarith [hpq c₁ hc₁]
    rw [hqc, hqc₁]; ring
  rw [h_integrand]; field_simp [hg]

/-- Action of the linear scattering operator $\mathcal{T}_B$ on a constant function. -/
lemma scatteringOp_const (B : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k c : ℝ) :
    scatteringOp B g (fun _ ↦ k) c = k * scatteringRate B g c := by
  rw [scatteringOp_def, scatteringRate_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ by ring

/-- The constant function $n \equiv 1$ satisfies $\mathcal{T}_B(1) = \Gamma_B$. -/
lemma scatteringOp_one (B : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    scatteringOp B g (fun _ ↦ 1) c = scatteringRate B g c := by
  simpa using scatteringOp_const B g 1 c

/-- The linear scattering right-hand side vanishes on every constant function. -/
lemma scatteringRhs_const (B : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k c : ℝ) :
    scatteringRhs B g (fun _ ↦ k) c = 0 := by
  rw [scatteringRhs_def, scatteringOp_const]; ring

/-- The linear scattering right-hand side vanishes on $n \equiv 1$. -/
lemma scatteringRhs_one (B : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    scatteringRhs B g (fun _ ↦ 1) c = 0 := scatteringRhs_const B g 1 c

/-- Normalized positive right and nonnegative left eigenfunctions $(n, m)$ of the linear
scattering operator $\mathcal{T}_B$ and its adjoint $\mathcal{T}_B^*$ with eigenvalue
$\Gamma_B$, normalized by $\int_{\mathbb{R}_+} n(c) g(c)\,\mathrm{d}c = 1$ and
$\int_{\mathbb{R}_+} n(c) m(c) g(c)\,\mathrm{d}c = 1$. -/
structure IsNormalizedEigenpair (B : ℝ → ℝ → ℝ) (g n m : ℝ → ℝ) : Prop where
  /-- Strict positivity of $n$ on $\mathbb{R}_+$. -/
  pos_n : ∀ c ∈ connDomain, 0 < n c
  /-- Nonnegativity of $m$ on $\mathbb{R}_+$. -/
  nonneg_m : ∀ c ∈ connDomain, 0 ≤ m c
  /-- Right eigenfunction equation $\Gamma_B(c) n(c) = (\mathcal{T}_B n)(c)$. -/
  right_eigen : ∀ c ∈ connDomain, scatteringRate B g c * n c = scatteringOp B g n c
  /-- Adjoint eigenfunction equation $\Gamma_B(c) m(c) = (\mathcal{T}_B^* m)(c)$. -/
  left_eigen : ∀ c ∈ connDomain, scatteringRate B g c * m c = scatteringAdjointOp B g m c
  /-- First normalization $\int_{\mathbb{R}_+} n(c) g(c)\,\mathrm{d}c = 1$. -/
  norm_n : ∫ c in connDomain, n c * g c = 1
  /-- Second normalization $\int_{\mathbb{R}_+} n(c) m(c) g(c)\,\mathrm{d}c = 1$. -/
  norm_nm : ∫ c in connDomain, n c * m c * g c = 1

/-- When $B$ is symmetric on $\mathbb{R}_+^2$, the operator $\mathcal{T}_B$ is self-adjoint
in $L^2(\mu)$, so $(n, m) = (1, 1)$ is a normalized eigenpair. -/
theorem isNormalizedEigenpair_one_of_symm {B : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : IsConnectivityDensity g)
    (hsymm : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ = B c₁ c) :
    IsNormalizedEigenpair B g (fun _ ↦ 1) (fun _ ↦ 1) where
  pos_n _ _ := zero_lt_one
  nonneg_m _ _ := zero_le_one
  right_eigen c _ := by rw [mul_one, scatteringOp_one]
  left_eigen c hc := by
    rw [mul_one, scatteringRate_def, scatteringAdjointOp_def]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ hc₁ ↦ ?_
    rw [hsymm c hc c₁ hc₁, mul_one]
  norm_n := by simpa only [one_mul] using hg.integral_eq_one
  norm_nm := by simpa only [one_mul] using hg.integral_eq_one

/-- $L^2(\mu)$-adjoint symmetry $\int_{\mathbb{R}_+} (\mathcal{T}_B k)(c) m(c) g(c)\,\mathrm{d}c
= \int_{\mathbb{R}_+} k(c) (\mathcal{T}_B^* m)(c) g(c)\,\mathrm{d}c$ by Fubini's theorem. -/
theorem scatteringOp_adjoint_symm {B : ℝ → ℝ → ℝ} {g k m : ℝ → ℝ}
    (hfub : Integrable (Function.uncurry fun c c₁ ↦ B c c₁ * k c₁ * m c * g c₁ * g c)
      ((volume.restrict connDomain).prod (volume.restrict connDomain))) :
    (∫ c in connDomain, scatteringOp B g k c * m c * g c) =
      ∫ c in connDomain, k c * scatteringAdjointOp B g m c * g c := by
  have hL : (∫ c in connDomain, scatteringOp B g k c * m c * g c) =
      ∫ c in connDomain, ∫ c₁ in connDomain,
        (Function.uncurry fun x y ↦ B x y * k y * m x * g y * g x) (c, c₁) := by
    refine setIntegral_congr_fun measurableSet_connDomain fun c _ ↦ ?_
    rw [scatteringOp_def, ← integral_mul_const, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ by
      simp only [Function.uncurry_apply_pair]; ring
  have hR : (∫ c in connDomain, k c * scatteringAdjointOp B g m c * g c) =
      ∫ c₁ in connDomain, ∫ c in connDomain,
        (Function.uncurry fun x y ↦ B x y * k y * m x * g y * g x) (c, c₁) := by
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ ?_
    rw [scatteringAdjointOp_def, ← integral_const_mul, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_connDomain fun c _ ↦ by
      simp only [Function.uncurry_apply_pair]; ring
  rw [hL, hR, ← integral_prod _ hfub, ← integral_prod_swap _]
  exact integral_prod (fun p : ℝ × ℝ ↦ B p.2 p.1 * k p.1 * m p.2 * g p.1 * g p.2)
    hfub.swap

/-! ### 2. General Relative Entropy Dissipation and Weighted Mass Conservation -/

/-- General Relative Entropy functional
$\mathcal{E}_H[h] := \int_{\mathbb{R}_+} m(c) n(c) H(h(c) / n(c)) g(c)\,\mathrm{d}c$. -/
noncomputable def relativeEntropy (H n m g h : ℝ → ℝ) : ℝ :=
  ∫ c in connDomain, m c * n c * H (h c / n c) * g c

/-- Unfolding lemma for `relativeEntropy`. -/
lemma relativeEntropy_def (H n m g h : ℝ → ℝ) :
    relativeEntropy H n m g h = ∫ c in connDomain, m c * n c * H (h c / n c) * g c := rfl

/-- First-order convexity inequality $H(x) - H(y) + H'(x)(y - x) \le 0$ for any differentiable
convex function $H : \mathbb{R} \to \mathbb{R}$. -/
lemma convex_subgradient_le_zero {H H' : ℝ → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) (hH_deriv : ∀ x, HasDerivAt H (H' x) x) (x y : ℝ) :
    H x - H y + H' x * (y - x) ≤ 0 := by
  have hslope : Tendsto (fun t : ℝ ↦ (H (x + t * (y - x)) - H x) / t)
      (𝓝[>] 0) (nhds (H' x * (y - x))) := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t * (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun t : ℝ ↦ H (x + t * (y - x))) (H' x * (y - x)) 0 := by
      simpa [Function.comp_def] using (hH_deriv (x + 0 * (y - x))).comp 0 hline
    simpa [slope_def_field, div_eq_inv_mul] using hcomp.tendsto_slope_zero_right
  have h_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (H (x + t * (y - x)) - H x) / t ≤ H y - H x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hH_conv.2 (mem_univ x) (mem_univ y)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have harg : (1 - t) • x + t • y = x + t * (y - x) := by simp only [smul_eq_mul]; ring
    rw [harg, smul_eq_mul, smul_eq_mul] at hconv
    rw [div_le_iff₀ ht.1]; linarith
  have hle := le_of_tendsto hslope h_ev
  linarith

/-- Pointwise relative entropy evolution identity along a solution
$h(t, c)$ of the linear scattering equation $\partial_t h = \mathcal{T}_B h - \Gamma_B h$. -/
theorem pointwise_relativeEntropy_deriv {B : ℝ → ℝ → ℝ} {g n m H H' : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {t c : ℝ}
    (hn : n c ≠ 0) (hn_all : ∀ c₁ ∈ connDomain, n c₁ ≠ 0)
    (heig_n : scatteringRate B g c * n c = scatteringOp B g n c)
    (hH_deriv : HasDerivAt H (H' (h t c / n c)) (h t c / n c))
    (hh_deriv : HasDerivAt (fun s ↦ h s c) (scatteringRhs B g (h t) c) t)
    (h_int_h : IntegrableOn (fun c₁ ↦ B c c₁ * h t c₁ * g c₁) connDomain volume)
    (h_int_n : IntegrableOn (fun c₁ ↦ B c c₁ * n c₁ * g c₁) connDomain volume) :
    HasDerivAt (fun s ↦ m c * n c * H (h s c / n c))
      (∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * H' (h t c / n c) * (h t c₁ / n c₁ - h t c / n c) * g c₁) t := by
  have hcomp : HasDerivAt (fun s ↦ m c * n c * H (h s c / n c))
      (m c * n c * (H' (h t c / n c) * (scatteringRhs B g (h t) c / n c))) t :=
    (hH_deriv.comp t (hh_deriv.div_const (n c))).const_mul (m c * n c)
  have h_rhs :
      m c * n c * (H' (h t c / n c) * (scatteringRhs B g (h t) c / n c)) =
        ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * H' (h t c / n c) * (h t c₁ / n c₁ - h t c / n c) * g c₁ := by
    have h_alg :
        m c * n c * (H' (h t c / n c) * (scatteringRhs B g (h t) c / n c)) =
          m c * H' (h t c / n c) * scatteringRhs B g (h t) c := by field_simp [hn]
    have h1 : scatteringRate B g c * h t c = (h t c / n c) * (scatteringRate B g c * n c) := by
      field_simp [hn]
    rw [h_alg, scatteringRhs_def, h1, heig_n, scatteringOp_def, scatteringOp_def,
      ← integral_const_mul, ← integral_sub h_int_h (h_int_n.const_mul (h t c / n c)),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ hc₁ ↦ ?_
    field_simp [hn, hn_all c₁ hc₁]
  rwa [h_rhs] at hcomp

/-- **General Relative Entropy dissipation identity**: for any
$C^1$ convex functional $H : \mathbb{R} \to \mathbb{R}$ and solution $h(t, c)$ to the linear
scattering equation, the time derivative of $\mathcal{E}_H[h(t)]$ equals a double integral with
nonpositive convexity-defect integrand, hence $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}_H[h(t)]
\le 0$. -/
theorem generalRelativeEntropy_hasDerivAt_and_nonpos
    {B : ℝ → ℝ → ℝ} {g n m H H' : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hH_conv : ConvexOn ℝ Set.univ H) (hH_deriv : ∀ x, HasDerivAt H (H' x) x)
    (h_sol : ∀ t, ∀ c ∈ connDomain, HasDerivAt (fun s ↦ h s c) (scatteringRhs B g (h t) c) t)
    (h_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun c ↦ m c * n c * H (h t c / n c) * g c)
        (volume.restrict connDomain))
    (h_int : IntegrableOn (fun c ↦ m c * n c * H (h t₀ c / n c) * g c) connDomain volume)
    (hd_meas : AEStronglyMeasurable
      (fun c ↦ m c * H' (h t₀ c / n c) * scatteringRhs B g (h t₀) c * g c)
      (volume.restrict connDomain))
    (h_dom : ∃ bound : ℝ → ℝ, IntegrableOn bound connDomain volume ∧
      ∀ᵐ c ∂volume.restrict connDomain, ∀ t ∈ Metric.ball t₀ 1,
        ‖m c * H' (h t c / n c) * scatteringRhs B g (h t) c * g c‖ ≤ bound c)
    (h_int_h : ∀ c ∈ connDomain, IntegrableOn (fun c₁ ↦ B c c₁ * h t₀ c₁ * g c₁) connDomain volume)
    (h_int_n : ∀ c ∈ connDomain, IntegrableOn (fun c₁ ↦ B c c₁ * n c₁ * g c₁) connDomain volume)
    (hfub₁ : Integrable
      (Function.uncurry fun c c₁ ↦ B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hfub₂ : Integrable
      (Function.uncurry fun c c₁ ↦ B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hfub₃ : Integrable
      (Function.uncurry fun c c₁ ↦
        B c c₁ * m c * n c₁ * H' (h t₀ c / n c) * (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hB_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ B c c₁) :
    let D := ∫ c in connDomain, ∫ c₁ in connDomain,
      B c c₁ * m c * n c₁ *
        (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁) +
          H' (h t₀ c / n c) * (h t₀ c₁ / n c₁ - h t₀ c / n c)) * g c₁ * g c
    HasDerivAt (fun t ↦ relativeEntropy H n m g (h t)) D t₀ ∧ D ≤ 0 := by
  intro D
  let μ := volume.restrict connDomain
  obtain ⟨bound, hbound_int, hbound_ae⟩ := h_dom
  have hdiff_ae : ∀ᵐ c ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun s ↦ m c * n c * H (h s c / n c) * g c)
        (m c * H' (h t c / n c) * scatteringRhs B g (h t) c * g c) t := by
    filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc t _
    have hn : n c ≠ 0 := (heig.pos_n c hc).ne'
    have hc2 := (((hH_deriv (h t c / n c)).comp t ((h_sol t c hc).div_const (n c))).const_mul
      (m c * n c)).mul_const (g c)
    have heq : m c * n c * (H' (h t c / n c) * (scatteringRhs B g (h t) c / n c)) * g c =
        m c * H' (h t c / n c) * scatteringRhs B g (h t) c * g c := by field_simp [hn]
    rwa [heq] at hc2
  have h_leibniz := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one) h_meas h_int hd_meas hbound_ae hbound_int hdiff_ae).2
  have h_eq12 :
      (∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁)) * g c₁ * g c) =
      ∫ p : ℝ × ℝ,
        ((Function.uncurry fun c c₁ ↦
            B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) p -
          (Function.uncurry fun c c₁ ↦
            B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c) p) ∂(μ.prod μ) := by
    dsimp only [μ]
    have hp12 := integral_prod
      ((Function.uncurry fun c c₁ ↦
          B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) -
        (Function.uncurry fun c c₁ ↦
          B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c))
      (hfub₁.sub hfub₂)
    refine Eq.trans ?_ hp12.symm
    refine setIntegral_congr_fun measurableSet_connDomain fun c _ ↦
      setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ by
        simp only [Pi.sub_apply, Function.uncurry_apply_pair]; ring
  have h_cancel :
      (∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁)) * g c₁ * g c) = 0 := by
    have h_split :
        (∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁)) * g c₁ * g c) =
        (∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) -
        (∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c) := by
      rw [h_eq12, integral_sub hfub₁ hfub₂, integral_prod _ hfub₁, integral_prod _ hfub₂]; rfl
    have h_term₁ :
        (∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) =
        ∫ c in connDomain, m c * scatteringRate B g c * n c * H (h t₀ c / n c) * g c := by
      refine setIntegral_congr_fun measurableSet_connDomain fun c hc ↦ ?_
      have h_pull :
          (∫ c₁ in connDomain, B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) =
            m c * (∫ c₁ in connDomain, B c c₁ * n c₁ * g c₁) * H (h t₀ c / n c) * g c := by
        rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ by ring
      rw [h_pull, ← scatteringOp_def, ← heig.right_eigen c hc]; ring
    have h_term₂ :
        (∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c) =
        ∫ c in connDomain, m c * scatteringRate B g c * n c * H (h t₀ c / n c) * g c := by
      have h_swap :
          (∫ c in connDomain, ∫ c₁ in connDomain,
            B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c) =
          ∫ c₁ in connDomain, ∫ c in connDomain,
            B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c := by
        change (∫ c in connDomain, ∫ c₁ in connDomain,
            (Function.uncurry fun x y ↦ B x y * m x * n y * H (h t₀ y / n y) * g y * g x) (c, c₁)) =
          ∫ c₁ in connDomain, ∫ c in connDomain,
            (Function.uncurry fun x y ↦ B x y * m x * n y * H (h t₀ y / n y) * g y * g x) (c, c₁)
        rw [← integral_prod _ hfub₂, ← integral_prod_swap _]
        exact integral_prod (fun p : ℝ × ℝ ↦ B p.2 p.1 * m p.2 * n p.1 *
          H (h t₀ p.1 / n p.1) * g p.1 * g p.2)
          hfub₂.swap
      rw [h_swap]
      refine setIntegral_congr_fun measurableSet_connDomain fun c₁ hc₁ ↦ ?_
      have h_pull :
          (∫ c in connDomain, B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c) =
            (∫ c in connDomain, B c c₁ * m c * g c) * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ := by
        rw [← integral_mul_const, ← integral_mul_const, ← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_connDomain fun c _ ↦ by ring
      rw [h_pull, ← scatteringAdjointOp_def, ← heig.left_eigen c₁ hc₁]; ring
    rw [h_split, h_term₁, h_term₂, sub_self]
  have hD_eq :
      (∫ c in connDomain, m c * H' (h t₀ c / n c) * scatteringRhs B g (h t₀) c * g c) = D := by
    have h_int_deriv :
        (∫ c in connDomain, m c * H' (h t₀ c / n c) * scatteringRhs B g (h t₀) c * g c) =
        ∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * H' (h t₀ c / n c) *
            (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c := by
      refine setIntegral_congr_fun measurableSet_connDomain fun c hc ↦ ?_
      have hn : n c ≠ 0 := (heig.pos_n c hc).ne'
      have hpt := pointwise_relativeEntropy_deriv (m := m) hn
        (fun c₁ hc₁ ↦ (heig.pos_n c₁ hc₁).ne')
        (heig.right_eigen c hc)
        (hH_deriv (h t₀ c / n c)) (h_sol t₀ c hc) (h_int_h c hc) (h_int_n c hc)
      have heq_deriv := (((hH_deriv (h t₀ c / n c)).comp t₀
        ((h_sol t₀ c hc).div_const (n c))).const_mul (m c * n c)).unique hpt
      have heq_lhs :
          m c * H' (h t₀ c / n c) * scatteringRhs B g (h t₀) c =
            m c * n c * (H' (h t₀ c / n c) * (scatteringRhs B g (h t₀) c / n c)) := by
        field_simp [hn]
      rw [heq_lhs, heq_deriv, ← integral_mul_const]
    dsimp only [D]
    have h_add_zero :
        (∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ *
            (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁) +
              H' (h t₀ c / n c) * (h t₀ c₁ / n c₁ - h t₀ c / n c)) * g c₁ * g c) =
        (∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁)) * g c₁ * g c) +
        (∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * H' (h t₀ c / n c) *
            (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c) := by
      have h_eq :
          (∫ c in connDomain, ∫ c₁ in connDomain,
            B c c₁ * m c * n c₁ *
              (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁) +
                H' (h t₀ c / n c) * (h t₀ c₁ / n c₁ - h t₀ c / n c)) * g c₁ * g c) =
          ∫ p : ℝ × ℝ,
            (((Function.uncurry fun c c₁ ↦
                B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) p -
              (Function.uncurry fun c c₁ ↦
                B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c) p) +
             (Function.uncurry fun c c₁ ↦
                B c c₁ * m c * n c₁ * H' (h t₀ c / n c) *
                  (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c) p) ∂(μ.prod μ) := by
        dsimp only [μ]
        have h_prod := integral_prod
          (((Function.uncurry fun c c₁ ↦
              B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) -
            (Function.uncurry fun c c₁ ↦
              B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c)) +
           (Function.uncurry fun c c₁ ↦
              B c c₁ * m c * n c₁ * H' (h t₀ c / n c) *
                (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c))
          ((hfub₁.sub hfub₂).add hfub₃)
        refine Eq.trans ?_ h_prod.symm
        refine setIntegral_congr_fun measurableSet_connDomain fun c _ ↦
          setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ by
            simp only [Pi.add_apply, Pi.sub_apply, Function.uncurry_apply_pair]; ring
      have h_add_prod :
          (∫ p : ℝ × ℝ,
            (((Function.uncurry fun c c₁ ↦
                B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) p -
              (Function.uncurry fun c c₁ ↦
                B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c) p) +
             (Function.uncurry fun c c₁ ↦
                B c c₁ * m c * n c₁ * H' (h t₀ c / n c) *
                  (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c) p) ∂(μ.prod μ)) =
          (∫ p : ℝ × ℝ,
            ((Function.uncurry fun c c₁ ↦
                B c c₁ * m c * n c₁ * H (h t₀ c / n c) * g c₁ * g c) p -
              (Function.uncurry fun c c₁ ↦
                B c c₁ * m c * n c₁ * H (h t₀ c₁ / n c₁) * g c₁ * g c) p) ∂(μ.prod μ)) +
          ∫ p : ℝ × ℝ,
            (Function.uncurry fun c c₁ ↦
              B c c₁ * m c * n c₁ * H' (h t₀ c / n c) *
                (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c) p ∂(μ.prod μ) :=
        integral_add (hfub₁.sub hfub₂) hfub₃
      have h_prod₃ :
          (∫ p : ℝ × ℝ,
            (Function.uncurry fun c c₁ ↦
              B c c₁ * m c * n c₁ * H' (h t₀ c / n c) *
                (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c) p ∂(μ.prod μ)) =
          ∫ c in connDomain, ∫ c₁ in connDomain,
            B c c₁ * m c * n c₁ * H' (h t₀ c / n c) *
              (h t₀ c₁ / n c₁ - h t₀ c / n c) * g c₁ * g c := by
        dsimp only [μ]
        rw [integral_prod _ hfub₃]
        rfl
      rw [h_eq, h_add_prod, ← h_eq12, h_prod₃]
    rw [h_add_zero, h_cancel, zero_add, h_int_deriv]
  refine ⟨by simpa only [relativeEntropy_def, hD_eq] using h_leibniz, ?_⟩
  dsimp only [D]
  refine setIntegral_nonpos measurableSet_connDomain fun c hc ↦
    setIntegral_nonpos measurableSet_connDomain fun c₁ hc₁ ↦ ?_
  have hconv := convex_subgradient_le_zero hH_conv hH_deriv (h t₀ c / n c) (h t₀ c₁ / n c₁)
  have hnonneg : 0 ≤ B c c₁ * m c * n c₁ * g c₁ * g c := by
    have := hB_nonneg c hc c₁ hc₁; have := heig.nonneg_m c hc
    have := (heig.pos_n c₁ hc₁).le; have := hg.nonneg c₁ hc₁; have := hg.nonneg c hc
    positivity
  have hprod :
      B c c₁ * m c * n c₁ *
        (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁) +
          H' (h t₀ c / n c) * (h t₀ c₁ / n c₁ - h t₀ c / n c)) * g c₁ * g c =
      (B c c₁ * m c * n c₁ * g c₁ * g c) *
        (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁) +
          H' (h t₀ c / n c) * (h t₀ c₁ / n c₁ - h t₀ c / n c)) := by ring
  rw [hprod]
  exact mul_nonpos_of_nonneg_of_nonpos hnonneg hconv

/-- **General Relative Entropy dissipation under uniform bounds**: discharges all Fubini and
dominated-convergence hypotheses for any $C^1$ convex $H : \mathbb{R} \to \mathbb{R}$. -/
theorem generalRelativeEntropy_hasDerivAt_of_bdd
    {B : ℝ → ℝ → ℝ} {g n m H H' : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {t₀ n₀ : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hH_conv : ConvexOn ℝ Set.univ H) (hH_deriv : ∀ x, HasDerivAt H (H' x) x)
    (h_sol : ∀ t, ∀ c ∈ connDomain, HasDerivAt (fun s ↦ h s c) (scatteringRhs B g (h t) c) t)
    (hh_meas : ∀ t, AEStronglyMeasurable (h t) (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hB_meas : AEStronglyMeasurable (Function.uncurry B)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hB_meas_c : ∀ c ∈ connDomain, AEStronglyMeasurable (B c) (volume.restrict connDomain))
    (hh_loc_bdd : ∀ s, ∃ M_h, ∀ r ∈ Metric.ball s 1, ∀ c ∈ connDomain, |h r c| ≤ M_h)
    (hm_bdd : ∃ M_m, ∀ c ∈ connDomain, m c ≤ M_m)
    (hn₀_pos : 0 < n₀) (hn₀ : ∀ c ∈ connDomain, n₀ ≤ n c)
    (hn_bdd : ∃ M_n, ∀ c ∈ connDomain, n c ≤ M_n)
    (hB_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ B c c₁)
    (hB_bdd : ∃ M_B, ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ ≤ M_B) :
    let D := ∫ c in connDomain, ∫ c₁ in connDomain,
      B c c₁ * m c * n c₁ *
        (H (h t₀ c / n c) - H (h t₀ c₁ / n c₁) +
          H' (h t₀ c / n c) * (h t₀ c₁ / n c₁ - h t₀ c / n c)) * g c₁ * g c
    HasDerivAt (fun t ↦ relativeEntropy H n m g (h t)) D t₀ ∧ D ≤ 0 := by
  obtain ⟨M_h, hM_h⟩ := hh_loc_bdd t₀
  obtain ⟨M_m, hM_m⟩ := hm_bdd
  obtain ⟨M_n, hM_n⟩ := hn_bdd
  obtain ⟨M_B, hM_B⟩ := hB_bdd
  have hM_h0 : 0 ≤ M_h := (abs_nonneg (h t₀ 1)).trans
    (hM_h t₀ (Metric.mem_ball_self zero_lt_one) 1 zero_lt_one)
  have hM_m0 : 0 ≤ M_m := (heig.nonneg_m 1 zero_lt_one).trans (hM_m 1 zero_lt_one)
  have hM_n0 : 0 ≤ M_n := (heig.pos_n 1 zero_lt_one).le.trans (hM_n 1 zero_lt_one)
  have hM_B0 : 0 ≤ M_B := (hB_nonneg 1 zero_lt_one 1 zero_lt_one).trans
    (hM_B 1 zero_lt_one 1 zero_lt_one)
  let M_u : ℝ := M_h / n₀
  have hM_u0 : 0 ≤ M_u := div_nonneg hM_h0 hn₀_pos.le
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun x ↦ (hH_deriv x).continuousAt
  have hH'_mono : Monotone H' := by
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := convex_subgradient_le_zero hH_conv hH_deriv x y
      have := convex_subgradient_le_zero hH_conv hH_deriv y x
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) (sub_pos.mpr hlt))
  let M_H' : ℝ := max |H' (-M_u)| |H' M_u|
  let M_H : ℝ := |H 0| + M_H' * M_u
  have hM_H'0 : 0 ≤ M_H' := (abs_nonneg _).trans (le_max_left _ _)
  have hH'_bdd : ∀ u : ℝ, |u| ≤ M_u → |H' u| ≤ M_H' := by
    intro u hu; rw [abs_le] at hu
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hH'_mono hu.1)),
      (hH'_mono hu.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hH_bdd : ∀ u : ℝ, |u| ≤ M_u → |H u| ≤ M_H := by
    intro u hu
    have h1 := convex_subgradient_le_zero hH_conv hH_deriv u 0
    have h2 := convex_subgradient_le_zero hH_conv hH_deriv 0 u
    have hH'0 := hH'_bdd 0 (by simpa using hM_u0)
    have hH'u := hH'_bdd u hu
    have hdiff : |H u - H 0| ≤ M_H' * M_u := by
      have ha1 : |H' 0 * u| ≤ M_H' * M_u := by
        rw [abs_mul]; exact mul_le_mul hH'0 hu (abs_nonneg u) hM_H'0
      have ha2 : |H' u * u| ≤ M_H' * M_u := by
        rw [abs_mul]; exact mul_le_mul hH'u hu (abs_nonneg u) hM_H'0
      rw [abs_le] at ha1 ha2 ⊢
      exact ⟨by linarith, by linarith⟩
    have htri : |H u| ≤ |H 0| + |H u - H 0| := by
      have : H u = H 0 + (H u - H 0) := by ring
      calc |H u| = |H 0 + (H u - H 0)| := by rw [← this]
        _ ≤ |H 0| + |H u - H 0| := abs_add_le _ _
    linarith
  have hu_bdd : ∀ r ∈ Metric.ball t₀ 1, ∀ c ∈ connDomain, |h r c / n c| ≤ M_u := by
    intro r hr c hc
    rw [abs_div, abs_of_nonneg (heig.pos_n c hc).le]
    exact div_le_div₀ hM_h0 (hM_h r hr c hc) hn₀_pos (hn₀ c hc)
  have hn_inv : AEStronglyMeasurable (fun c ↦ (n c)⁻¹) (volume.restrict connDomain) :=
    hn_meas.aemeasurable.inv.aestronglyMeasurable
  refine generalRelativeEntropy_hasDerivAt_and_nonpos hg heig hH_conv hH_deriv h_sol
    (Eventually.of_forall fun r ↦
      (((hm_meas.mul hn_meas).mul
        (hH_cont.comp_aestronglyMeasurable ((hh_meas r).mul hn_inv))).mul
        hg.integrable.aestronglyMeasurable))
    (integrableOn_mn_mul_density hg hm_meas hn_meas
      (hH_cont.comp_aestronglyMeasurable ((hh_meas t₀).mul hn_inv))
      heig.nonneg_m hM_m (fun c hc ↦ (heig.pos_n c hc).le) hM_n
      (fun c hc ↦ hH_bdd _ (hu_bdd t₀ (Metric.mem_ball_self zero_lt_one) c hc)))
    (((hm_meas.mul (hH'_mono.measurable.comp_aemeasurable
        ((hh_meas t₀).mul hn_inv).aemeasurable).aestronglyMeasurable).mul
      (((hB_meas.mul (hh_meas t₀).comp_snd).mul
        hg.integrable.aestronglyMeasurable.comp_snd).integral_prod_right'.sub
        ((hB_meas.mul hg.integrable.aestronglyMeasurable.comp_snd).integral_prod_right'.mul
          (hh_meas t₀)))).mul
      hg.integrable.aestronglyMeasurable)
    ⟨fun c ↦ M_m * M_H' * (2 * M_B * M_h) * g c,
      hg.integrable.const_mul (M_m * M_H' * (2 * M_B * M_h)), by
        filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc r hr
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (heig.nonneg_m c hc), abs_of_nonneg (hg.nonneg c hc)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul (hM_m c hc) (hH'_bdd _ (hu_bdd r hr c hc)) (abs_nonneg _) hM_m0)
            (scatteringRhs_bound_of_bdd hg hB_meas_c hB_nonneg hM_B (hh_meas r) (hM_h r hr) hc)
            (abs_nonneg _) (mul_nonneg hM_m0 hM_H'0))
          (hg.nonneg c hc)⟩
    (fun c hc ↦ integrableOn_of_bound_mul_density (C := M_B * M_h) hg
      ((hB_meas_c c hc).mul (hh_meas t₀)) fun c₁ hc₁ ↦ ?_)
    (fun c hc ↦ integrableOn_of_bound_mul_density (C := M_B * M_n) hg
      ((hB_meas_c c hc).mul hn_meas) fun c₁ hc₁ ↦ ?_)
    (integrable_prod_of_bound_mul_density (C := M_B * M_m * M_n * M_H) hg
      (((hB_meas.mul hm_meas.comp_fst).mul hn_meas.comp_snd).mul
        (hH_cont.comp_aestronglyMeasurable ((hh_meas t₀).comp_fst.mul hn_inv.comp_fst)))
      fun c hc c₁ hc₁ ↦ ?_)
    (integrable_prod_of_bound_mul_density (C := M_B * M_m * M_n * M_H) hg
      (((hB_meas.mul hm_meas.comp_fst).mul hn_meas.comp_snd).mul
        (hH_cont.comp_aestronglyMeasurable ((hh_meas t₀).comp_snd.mul hn_inv.comp_snd)))
      fun c hc c₁ hc₁ ↦ ?_)
    (integrable_prod_of_bound_mul_density (C := M_B * M_m * M_n * M_H' * (2 * M_u)) hg
      ((((hB_meas.mul hm_meas.comp_fst).mul hn_meas.comp_snd).mul
        (hH'_mono.measurable.comp_aemeasurable
          ((hh_meas t₀).comp_fst.mul hn_inv.comp_fst).aemeasurable).aestronglyMeasurable).mul
        (((hh_meas t₀).comp_snd.mul hn_inv.comp_snd).sub
          ((hh_meas t₀).comp_fst.mul hn_inv.comp_fst)))
      fun c hc c₁ hc₁ ↦ ?_)
    hB_nonneg
  · rw [abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁)]
    exact mul_le_mul (hM_B c hc c₁ hc₁)
      (hM_h t₀ (Metric.mem_ball_self zero_lt_one) c₁ hc₁) (abs_nonneg _) hM_B0
  · rw [abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁), abs_of_nonneg (heig.pos_n c₁ hc₁).le]
    exact mul_le_mul (hM_B c hc c₁ hc₁) (hM_n c₁ hc₁) (heig.pos_n c₁ hc₁).le hM_B0
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁),
      abs_of_nonneg (heig.nonneg_m c hc), abs_of_nonneg (heig.pos_n c₁ hc₁).le]
    have hbmn : B c c₁ * m c * n c₁ ≤ M_B * M_m * M_n :=
      mul_le_mul (mul_le_mul (hM_B c hc c₁ hc₁) (hM_m c hc) (heig.nonneg_m c hc) hM_B0)
        (hM_n c₁ hc₁) (heig.pos_n c₁ hc₁).le (mul_nonneg hM_B0 hM_m0)
    exact mul_le_mul hbmn (hH_bdd _ (hu_bdd t₀ (Metric.mem_ball_self zero_lt_one) c hc))
      (abs_nonneg _) (mul_nonneg (mul_nonneg hM_B0 hM_m0) hM_n0)
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁),
      abs_of_nonneg (heig.nonneg_m c hc), abs_of_nonneg (heig.pos_n c₁ hc₁).le]
    have hbmn : B c c₁ * m c * n c₁ ≤ M_B * M_m * M_n :=
      mul_le_mul (mul_le_mul (hM_B c hc c₁ hc₁) (hM_m c hc) (heig.nonneg_m c hc) hM_B0)
        (hM_n c₁ hc₁) (heig.pos_n c₁ hc₁).le (mul_nonneg hM_B0 hM_m0)
    exact mul_le_mul hbmn (hH_bdd _ (hu_bdd t₀ (Metric.mem_ball_self zero_lt_one) c₁ hc₁))
      (abs_nonneg _) (mul_nonneg (mul_nonneg hM_B0 hM_m0) hM_n0)
  · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁),
      abs_of_nonneg (heig.nonneg_m c hc), abs_of_nonneg (heig.pos_n c₁ hc₁).le]
    have h1 := hu_bdd t₀ (Metric.mem_ball_self zero_lt_one) c hc
    have h2 := hu_bdd t₀ (Metric.mem_ball_self zero_lt_one) c₁ hc₁
    have hbmn : B c c₁ * m c * n c₁ ≤ M_B * M_m * M_n :=
      mul_le_mul (mul_le_mul (hM_B c hc c₁ hc₁) (hM_m c hc) (heig.nonneg_m c hc) hM_B0)
        (hM_n c₁ hc₁) (heig.pos_n c₁ hc₁).le (mul_nonneg hM_B0 hM_m0)
    exact mul_le_mul (mul_le_mul hbmn (hH'_bdd _ h1) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hM_B0 hM_m0) hM_n0))
      ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (by positivity)

/-- **Conservation of weighted mass**: specializing the General Relative
Entropy identity to $H(u) = u$ proves that $\rho(t) := \int_{\mathbb{R}_+} m(c) h(t, c)
g(c)\,\mathrm{d}c$ is constant in time. -/
theorem scattering_weightedMass_conserved_of_bdd
    {B : ℝ → ℝ → ℝ} {g n m : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {n₀ : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (h_sol : ∀ t, ∀ c ∈ connDomain, HasDerivAt (fun s ↦ h s c) (scatteringRhs B g (h t) c) t)
    (hh_meas : ∀ t, AEStronglyMeasurable (h t) (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hB_meas : AEStronglyMeasurable (Function.uncurry B)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hB_meas_c : ∀ c ∈ connDomain, AEStronglyMeasurable (B c) (volume.restrict connDomain))
    (hh_loc_bdd : ∀ t₀, ∃ M_h, ∀ t ∈ Metric.ball t₀ 1, ∀ c ∈ connDomain, |h t c| ≤ M_h)
    (hm_bdd : ∃ M_m, ∀ c ∈ connDomain, m c ≤ M_m)
    (hn₀_pos : 0 < n₀) (hn₀ : ∀ c ∈ connDomain, n₀ ≤ n c)
    (hn_bdd : ∃ M_n, ∀ c ∈ connDomain, n c ≤ M_n)
    (hB_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ B c c₁)
    (hB_bdd : ∃ M_B, ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ ≤ M_B) (t : ℝ) :
    (∫ c in connDomain, m c * h t c * g c) = ∫ c in connDomain, m c * h 0 c * g c := by
  have h_deriv_zero : ∀ s : ℝ, HasDerivAt (fun r ↦ ∫ c in connDomain, m c * h r c * g c) 0 s := by
    intro s
    have hgre := (generalRelativeEntropy_hasDerivAt_of_bdd (H := id) (H' := fun _ ↦ 1)
      (t₀ := s) (n₀ := n₀) hg heig (convexOn_id convex_univ) (fun x ↦ hasDerivAt_id x) h_sol
      hh_meas hm_meas hn_meas hB_meas hB_meas_c hh_loc_bdd hm_bdd hn₀_pos hn₀ hn_bdd
      hB_nonneg hB_bdd).1
    have hrel_eq : (fun r ↦ relativeEntropy id n m g (h r)) =
        (fun r ↦ ∫ c in connDomain, m c * h r c * g c) := by
      ext r
      refine setIntegral_congr_fun measurableSet_connDomain fun c hc ↦ ?_
      simp only [id_eq]; field_simp [(heig.pos_n c hc).ne']
    have hD_zero : (∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ *
          (id (h s c / n c) - id (h s c₁ / n c₁) +
            (1 : ℝ) * (h s c₁ / n c₁ - h s c / n c)) * g c₁ * g c) = 0 := by
      simp only [id_eq, one_mul, sub_add_sub_cancel', sub_self, mul_zero, zero_mul, integral_zero]
    rw [hrel_eq, hD_zero] at hgre; exact hgre
  exact is_const_of_deriv_eq_zero (fun s ↦ (h_deriv_zero s).differentiableAt)
    (fun s ↦ (h_deriv_zero s).deriv) t 0

end Papers.arxiv_2407_03375
