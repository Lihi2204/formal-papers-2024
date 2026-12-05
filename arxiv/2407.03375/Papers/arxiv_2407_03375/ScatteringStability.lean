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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2407_03375.GeneralRelativeEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral-Gap Poincaré Decay, Ochrombel Equilibrium, and Continuous Opinion Stability

Formalization of Section 3.1 (`\label{eq:gen.entr}`, Theorem 2 `\label{rho}`), Section 3.2
(`\label{eq:micro}`--`\label{thm5}`), and the Appendix quadratic entropy dissipation, weighted
Poincaré inequality, and Gronwall decay proof of Burger, Loy, and Rossi,
*"Asymptotic and stability analysis of kinetic models for opinion formation on networks: an
Allen-Cahn approach"* (`arXiv:2407.03375v1`), proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2407_03375

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Quadratic Entropy Dissipation Identity -/

private lemma convexOn_sq : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'; simp only [smul_eq_mul]; nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
  · ext u; simp [sq]
  · simp [two_mul]

private lemma integrable_quad_diff_prod
    {B : ℝ → ℝ → ℝ} {g n m f : ℝ → ℝ} {n₀ M_f M_m M_n M_B : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hf_meas : AEStronglyMeasurable f (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hB_meas : AEStronglyMeasurable (Function.uncurry B)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hf_bdd : ∀ c ∈ connDomain, |f c| ≤ M_f) (hm_bdd : ∀ c ∈ connDomain, m c ≤ M_m)
    (hn₀_pos : 0 < n₀) (hn₀ : ∀ c ∈ connDomain, n₀ ≤ n c) (hn_bdd : ∀ c ∈ connDomain, n c ≤ M_n)
    (hB_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ B c c₁)
    (hB_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ ≤ M_B) :
    Integrable (Function.uncurry fun c c₁ ↦
      B c c₁ * m c * n c₁ * (f c / n c - f c₁ / n c₁) ^ 2 * g c₁ * g c)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)) := by
  have hMf0 : 0 ≤ M_f := (abs_nonneg (f 1)).trans (hf_bdd 1 zero_lt_one)
  have hMm0 : 0 ≤ M_m := (heig.nonneg_m 1 zero_lt_one).trans (hm_bdd 1 zero_lt_one)
  have hMn0 : 0 ≤ M_n := (heig.pos_n 1 zero_lt_one).le.trans (hn_bdd 1 zero_lt_one)
  have hMB0 : 0 ≤ M_B := (hB_nonneg 1 zero_lt_one 1 zero_lt_one).trans
    (hB_bdd 1 zero_lt_one 1 zero_lt_one)
  let M_u : ℝ := M_f / n₀
  have hu_bdd : ∀ c ∈ connDomain, |f c / n c| ≤ M_u := fun c hc ↦ by
    rw [abs_div, abs_of_nonneg (heig.pos_n c hc).le]
    exact div_le_div₀ hMf0 (hf_bdd c hc) hn₀_pos (hn₀ c hc)
  have hn_inv : AEStronglyMeasurable (fun c ↦ (n c)⁻¹) (volume.restrict connDomain) :=
    hn_meas.aemeasurable.inv.aestronglyMeasurable
  refine integrable_prod_of_bound_mul_density (C := M_B * M_m * M_n * (2 * M_u) ^ 2) hg
    ((((hB_meas.mul hm_meas.comp_fst).mul hn_meas.comp_snd).mul
      (((hf_meas.comp_fst.mul hn_inv.comp_fst).sub
        (hf_meas.comp_snd.mul hn_inv.comp_snd)).pow 2))) fun c hc c₁ hc₁ ↦ ?_
  have h1 := hu_bdd c hc; have h2 := hu_bdd c₁ hc₁
  have hdiff : |(f c / n c - f c₁ / n c₁) ^ 2| ≤ (2 * M_u) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub (f c / n c) (f c₁ / n c₁)).trans (by linarith)) 2
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁),
    abs_of_nonneg (heig.nonneg_m c hc), abs_of_nonneg (heig.pos_n c₁ hc₁).le]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hB_bdd c hc c₁ hc₁) (hm_bdd c hc)
    (heig.nonneg_m c hc) hMB0) (hn_bdd c₁ hc₁) (heig.pos_n c₁ hc₁).le (mul_nonneg hMB0 hMm0))
    hdiff (abs_nonneg _) (mul_nonneg (mul_nonneg hMB0 hMm0) hMn0)

/-- **Quadratic Relative Entropy dissipation identity** (Appendix): specializing the General
Relative Entropy dissipation theorem to $H(u) = u^2$ and $H'(u) = 2u$ via
$u^2 - v^2 + 2u(v - u) = -(u - v)^2$. -/
theorem quadraticRelativeEntropy_hasDerivAt
    {B : ℝ → ℝ → ℝ} {g n m : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {t₀ n₀ : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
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
    HasDerivAt (fun t ↦ ∫ c in connDomain, m c * n c * (h t c / n c) ^ 2 * g c)
      (-∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (h t₀ c / n c - h t₀ c₁ / n c₁) ^ 2 * g c₁ * g c) t₀ := by
  have hgre := (generalRelativeEntropy_hasDerivAt_of_bdd (H := fun x ↦ x ^ 2)
    (H' := fun x ↦ 2 * x) (t₀ := t₀) (n₀ := n₀) hg heig convexOn_sq hasDerivAt_sq h_sol
    hh_meas hm_meas hn_meas hB_meas hB_meas_c hh_loc_bdd hm_bdd hn₀_pos hn₀ hn_bdd
    hB_nonneg hB_bdd).1
  have h_inner : ∀ c : ℝ,
      (∫ c₁ in connDomain, B c c₁ * m c * n c₁ *
        ((h t₀ c / n c) ^ 2 - (h t₀ c₁ / n c₁) ^ 2 +
          (2 * (h t₀ c / n c)) * (h t₀ c₁ / n c₁ - h t₀ c / n c)) * g c₁ * g c) =
      -∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (h t₀ c / n c - h t₀ c₁ / n c₁) ^ 2 * g c₁ * g c := fun c ↦ by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ by ring
  simp_rw [h_inner, integral_neg] at hgre; exact hgre

/-- Fubini-swapped form of `quadraticRelativeEntropy_hasDerivAt` under $(c, c_1) \leftrightarrow
(c_1, c)$. -/
theorem quadraticRelativeEntropy_hasDerivAt_swapped
    {B : ℝ → ℝ → ℝ} {g n m : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {t₀ n₀ : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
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
    HasDerivAt (fun t ↦ ∫ c in connDomain, m c * n c * (h t c / n c) ^ 2 * g c)
      (-∫ c in connDomain, ∫ c₁ in connDomain,
        B c₁ c * m c₁ * n c * (h t₀ c / n c - h t₀ c₁ / n c₁) ^ 2 * g c₁ * g c) t₀ := by
  have hbase := quadraticRelativeEntropy_hasDerivAt (t₀ := t₀) (n₀ := n₀) hg heig h_sol hh_meas
    hm_meas hn_meas hB_meas hB_meas_c hh_loc_bdd hm_bdd hn₀_pos hn₀ hn_bdd hB_nonneg hB_bdd
  obtain ⟨M_h, hM_h⟩ := hh_loc_bdd t₀; obtain ⟨M_m, hM_m⟩ := hm_bdd
  obtain ⟨M_n, hM_n⟩ := hn_bdd; obtain ⟨M_B, hM_B⟩ := hB_bdd
  have hfub := integrable_quad_diff_prod (n₀ := n₀) hg heig (hh_meas t₀) hm_meas hn_meas hB_meas
    (hM_h t₀ (Metric.mem_ball_self zero_lt_one)) hM_m hn₀_pos hn₀ hM_n hB_nonneg hM_B
  have hL : (∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (h t₀ c / n c - h t₀ c₁ / n c₁) ^ 2 * g c₁ * g c) =
      ∫ c in connDomain, ∫ c₁ in connDomain, (Function.uncurry fun x y ↦
        B x y * m x * n y * (h t₀ x / n x - h t₀ y / n y) ^ 2 * g y * g x) (c, c₁) := rfl
  have hR : (∫ c in connDomain, ∫ c₁ in connDomain,
        B c₁ c * m c₁ * n c * (h t₀ c / n c - h t₀ c₁ / n c₁) ^ 2 * g c₁ * g c) =
      ∫ c₁ in connDomain, ∫ c in connDomain, (Function.uncurry fun x y ↦
        B x y * m x * n y * (h t₀ x / n x - h t₀ y / n y) ^ 2 * g y * g x) (c, c₁) :=
    setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦
      setIntegral_congr_fun measurableSet_connDomain fun c _ ↦ by
        simp only [Function.uncurry_apply_pair]; ring
  have hswap : (∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (h t₀ c / n c - h t₀ c₁ / n c₁) ^ 2 * g c₁ * g c) =
      ∫ c in connDomain, ∫ c₁ in connDomain,
        B c₁ c * m c₁ * n c * (h t₀ c / n c - h t₀ c₁ / n c₁) ^ 2 * g c₁ * g c := by
    rw [hL, hR, ← integral_prod _ hfub, ← integral_prod_swap _]
    exact integral_prod (fun p : ℝ × ℝ ↦
      B p.2 p.1 * m p.2 * n p.1 * (h t₀ p.2 / n p.2 - h t₀ p.1 / n p.1) ^ 2 * g p.1 * g p.2)
      hfub.swap
  rwa [hswap] at hbase

/-! ### 2. Weighted Poincaré Inequality -/

/-- Sufficient weight-and-lower-bound bundle (`\label{nu}`, Appendix) guaranteeing a positive
spectral gap for the weighted Poincaré inequality. -/
structure HasWeightedPoincareBound (B : ℝ → ℝ → ℝ) (g n m : ℝ → ℝ) where
  /-- Positive weight function $\psi(c_*)$ on $\mathbb{R}_+$. -/
  ψ : ℝ → ℝ
  /-- Positive lower-bound coupling constant $\nu_2 > 0$. -/
  ν₂ : ℝ
  /-- Measurability of $\psi$. -/
  ψ_meas : Measurable ψ
  /-- Strict positivity of $\psi$ on $\mathbb{R}_+$. -/
  ψ_pos : ∀ c ∈ connDomain, 0 < ψ c
  /-- Strict positivity of $\nu_2$. -/
  ν₂_pos : 0 < ν₂
  /-- Pointwise lower bound $\nu_2 \psi(c_*) n(c) \le B(c, c_*)$ on $\mathbb{R}_+^2$. -/
  lower_bound : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, ν₂ * ψ c₁ * n c ≤ B c c₁
  /-- Finiteness $\nu_1 = \int_{\mathbb{R}_+} \frac{n(c) m(c)^2}{\psi(c)} g(c)\,\mathrm{d}c
  < \infty$. -/
  inv_integrable : IntegrableOn (fun c ↦ n c * m c ^ 2 / ψ c * g c) connDomain volume

/-- Weighted inverse-moment integral $\nu_1 := \int_{\mathbb{R}_+} \frac{n(c) m(c)^2}{\psi(c)}
g(c)\,\mathrm{d}c$. -/
noncomputable def poincareWeightIntegral (g n m ψ : ℝ → ℝ) : ℝ :=
  ∫ c in connDomain, n c * m c ^ 2 / ψ c * g c

/-- Unfolding lemma for `poincareWeightIntegral`. -/
lemma poincareWeightIntegral_def (g n m ψ : ℝ → ℝ) :
    poincareWeightIntegral g n m ψ = ∫ c in connDomain, n c * m c ^ 2 / ψ c * g c := rfl

/-- Weighted Poincaré spectral-gap constant $\nu_3 := \nu_2 / \nu_1 > 0$ associated with
$\nu_2 \psi(c_*) n(c) \le B(c, c_*)$. -/
noncomputable def poincareSpectralGap (_B : ℝ → ℝ → ℝ) (g n m ψ : ℝ → ℝ) (ν₂ : ℝ) : ℝ :=
  ν₂ / poincareWeightIntegral g n m ψ

/-- Unfolding lemma for `poincareSpectralGap`. -/
lemma poincareSpectralGap_def (B : ℝ → ℝ → ℝ) (g n m ψ : ℝ → ℝ) (ν₂ : ℝ) :
    poincareSpectralGap B g n m ψ ν₂ = ν₂ / poincareWeightIntegral g n m ψ := rfl

/-- Strict positivity of $\nu_1 = \int_{\mathbb{R}_+} \frac{n(c) m(c)^2}{\psi(c)}
g(c)\,\mathrm{d}c$ under normalized eigenpair conditions. -/
theorem poincareWeightIntegral_pos
    {B : ℝ → ℝ → ℝ} {g n m ψ : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hψ_pos : ∀ c ∈ connDomain, 0 < ψ c)
    (h_int : IntegrableOn (fun c ↦ n c * m c ^ 2 / ψ c * g c) connDomain volume) :
    0 < poincareWeightIntegral g n m ψ := by
  let μ := volume.restrict connDomain
  let f : ℝ → ℝ := fun c ↦ n c * m c ^ 2 / ψ c * g c
  have hnn : 0 ≤ᵐ[μ] f := ae_restrict_of_forall_mem measurableSet_connDomain fun c hc ↦ by
    have := (heig.pos_n c hc).le; have := hψ_pos c hc; have := hg.nonneg c hc
    dsimp only [f]; positivity
  have hint_nn : 0 ≤ poincareWeightIntegral g n m ψ := integral_nonneg_of_ae hnn
  by_contra h_le; push Not at h_le
  have hae_zero : ∀ᵐ c ∂μ, f c = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn h_int).mp (le_antisymm h_le hint_nn)
  have hae_nm : ∀ᵐ c ∂μ, n c * m c * g c = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_connDomain, hae_zero] with c hc hfc
    dsimp only [f] at hfc
    by_cases hgc : g c = 0
    · simp [hgc]
    · have hfrac : n c * m c ^ 2 / ψ c = 0 := (mul_eq_zero.mp hfc).resolve_right hgc
      have hnum : n c * m c ^ 2 = 0 := (div_eq_zero_iff.mp hfrac).resolve_right (hψ_pos c hc).ne'
      have hm0 : m c = 0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hnum).resolve_left (heig.pos_n c hc).ne')
      simp [hm0]
  linarith [heig.norm_nm, show ∫ c in connDomain, n c * m c * g c = 0 from
    integral_eq_zero_of_ae hae_nm]

/-- Strict positivity of the weighted Poincaré spectral gap $\nu_3 > 0$. -/
theorem poincareSpectralGap_pos
    {B : ℝ → ℝ → ℝ} {g n m ψ : ℝ → ℝ} {ν₂ : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hψ_pos : ∀ c ∈ connDomain, 0 < ψ c) (hν₂_pos : 0 < ν₂)
    (h_int : IntegrableOn (fun c ↦ n c * m c ^ 2 / ψ c * g c) connDomain volume) :
    0 < poincareSpectralGap B g n m ψ ν₂ :=
  div_pos hν₂_pos (poincareWeightIntegral_pos hg heig hψ_pos h_int)

/-- Constructing `HasWeightedPoincareBound` from a positive uniform lower bound $b_{\min} \le
B(c, c_*)$ and bounded eigenfunctions $(n, m)$ by taking $\psi \equiv 1$ and $\nu_2 = b_{\min} /
M_n$. -/
noncomputable def hasWeightedPoincareBound_of_uniform_lower_bound
    {B : ℝ → ℝ → ℝ} {g n m : ℝ → ℝ} {bMin M_n M_m : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hn_bdd : ∀ c ∈ connDomain, n c ≤ M_n) (hm_bdd : ∀ c ∈ connDomain, m c ≤ M_m)
    (hbMin_pos : 0 < bMin)
    (hB_lb : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, bMin ≤ B c c₁) :
    HasWeightedPoincareBound B g n m where
  ψ := fun _ ↦ 1
  ν₂ := bMin / M_n
  ψ_meas := measurable_const
  ψ_pos _ _ := zero_lt_one
  ν₂_pos := div_pos hbMin_pos ((heig.pos_n 1 zero_lt_one).trans_le (hn_bdd 1 zero_lt_one))
  lower_bound c hc c₁ hc₁ := by
    have hMn_pos : 0 < M_n := (heig.pos_n 1 zero_lt_one).trans_le (hn_bdd 1 zero_lt_one)
    calc (bMin / M_n) * (1 : ℝ) * n c = bMin * (n c / M_n) := by ring
      _ ≤ bMin * 1 := mul_le_mul_of_nonneg_left ((div_le_one hMn_pos).mpr (hn_bdd c hc))
          hbMin_pos.le
      _ ≤ B c c₁ := by linarith [hB_lb c hc c₁ hc₁]
  inv_integrable := by
    have hMn0 : 0 ≤ M_n := (heig.pos_n 1 zero_lt_one).le.trans (hn_bdd 1 zero_lt_one)
    have hmeas : AEStronglyMeasurable (fun c ↦ n c * m c ^ 2 / 1)
        (volume.restrict connDomain) := (hn_meas.mul (hm_meas.pow 2)).mul_const (1 : ℝ)⁻¹
    refine integrableOn_of_bound_mul_density (C := M_n * M_m ^ 2) hg hmeas fun c hc ↦ ?_
    rw [div_one, abs_of_nonneg (mul_nonneg (heig.pos_n c hc).le (sq_nonneg _))]
    exact mul_le_mul (hn_bdd c hc)
      (pow_le_pow_left₀ (heig.nonneg_m c hc) (hm_bdd c hc) 2) (sq_nonneg _) hMn0

private lemma sqrt_ψn_mul_sqrt_inv {ψ n m : ℝ} (hψ : 0 < ψ) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    Real.sqrt (ψ * n) * Real.sqrt (n * m ^ 2 / ψ) = n * m := by
  rw [← Real.sqrt_mul (by positivity)]
  have halg : ψ * n * (n * m ^ 2 / ψ) = (n * m) ^ 2 := by field_simp [hψ.ne']
  rw [halg, Real.sqrt_sq (by positivity)]

private lemma integrableOn_mn_of_poincare
    {B : ℝ → ℝ → ℝ} {g n m : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hp : HasWeightedPoincareBound B g n m)
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hψn_int : IntegrableOn (fun c ↦ hp.ψ c * n c * g c) connDomain volume) :
    IntegrableOn (fun c ↦ m c * n c * g c) connDomain volume := by
  refine Integrable.mono' ((hψn_int.add hp.inv_integrable).const_mul (1 / 2 : ℝ))
    ((hm_meas.mul hn_meas).mul hg.integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc
  have hψ := hp.ψ_pos c hc; have hn := (heig.pos_n c hc).le; have hm := heig.nonneg_m c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := hg.nonneg c hc; positivity)]
  have hsq : 0 ≤ (Real.sqrt (hp.ψ c * n c) - Real.sqrt (n c * m c ^ 2 / hp.ψ c)) ^ 2 :=
    sq_nonneg _
  have hsq' : 0 ≤ hp.ψ c * n c - 2 * (n c * m c) + n c * m c ^ 2 / hp.ψ c := by
    have hexp : (Real.sqrt (hp.ψ c * n c) - Real.sqrt (n c * m c ^ 2 / hp.ψ c)) ^ 2 =
        Real.sqrt (hp.ψ c * n c) ^ 2 -
          2 * (Real.sqrt (hp.ψ c * n c) * Real.sqrt (n c * m c ^ 2 / hp.ψ c)) +
          Real.sqrt (n c * m c ^ 2 / hp.ψ c) ^ 2 := by ring
    rw [hexp, Real.sq_sqrt (by positivity), sqrt_ψn_mul_sqrt_inv hψ hn hm,
      Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  calc m c * n c * g c
      ≤ ((1 / 2 : ℝ) * (hp.ψ c * n c + n c * m c ^ 2 / hp.ψ c)) * g c :=
        mul_le_mul_of_nonneg_right (by linarith) (hg.nonneg c hc)
    _ = (1 / 2 : ℝ) * (hp.ψ c * n c * g c + n c * m c ^ 2 / hp.ψ c * g c) := by ring

private lemma one_le_poincareWeightIntegral_mul_weight
    {B : ℝ → ℝ → ℝ} {g n m : ℝ → ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hp : HasWeightedPoincareBound B g n m)
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hψn_int : IntegrableOn (fun c ↦ hp.ψ c * n c * g c) connDomain volume) :
    1 ≤ poincareWeightIntegral g n m hp.ψ * ∫ c in connDomain, hp.ψ c * n c * g c := by
  let ν₁ := poincareWeightIntegral g n m hp.ψ
  have hν₁ := poincareWeightIntegral_pos hg heig hp.ψ_pos hp.inv_integrable
  have hnm_int : IntegrableOn (fun c ↦ n c * m c * g c) connDomain volume := by
    have heq : (fun c ↦ n c * m c * g c) = (fun c ↦ m c * n c * g c) := by ext c; ring
    rw [heq]; exact integrableOn_mn_of_poincare hg heig hp hn_meas hm_meas hψn_int
  have h_nonneg :
      0 ≤ ∫ c in connDomain,
        (ν₁ * Real.sqrt (hp.ψ c * n c) - Real.sqrt (n c * m c ^ 2 / hp.ψ c)) ^ 2 * g c :=
    setIntegral_nonneg measurableSet_connDomain fun c hc ↦ by
      have := hg.nonneg c hc; positivity
  have h_eq :
      EqOn (fun c ↦ (ν₁ * Real.sqrt (hp.ψ c * n c) -
          Real.sqrt (n c * m c ^ 2 / hp.ψ c)) ^ 2 * g c)
        (fun c ↦ (ν₁ ^ 2 * (hp.ψ c * n c * g c) - 2 * ν₁ * (n c * m c * g c)) +
          n c * m c ^ 2 / hp.ψ c * g c) connDomain := fun c hc ↦ by
    have hψ := hp.ψ_pos c hc; have hn := (heig.pos_n c hc).le; have hm := heig.nonneg_m c hc
    calc (ν₁ * Real.sqrt (hp.ψ c * n c) - Real.sqrt (n c * m c ^ 2 / hp.ψ c)) ^ 2 * g c
        = (ν₁ ^ 2 * Real.sqrt (hp.ψ c * n c) ^ 2 -
            2 * ν₁ * (Real.sqrt (hp.ψ c * n c) * Real.sqrt (n c * m c ^ 2 / hp.ψ c)) +
            Real.sqrt (n c * m c ^ 2 / hp.ψ c) ^ 2) * g c := by ring
      _ = (ν₁ ^ 2 * (hp.ψ c * n c * g c) - 2 * ν₁ * (n c * m c * g c)) +
            n c * m c ^ 2 / hp.ψ c * g c := by
          rw [Real.sq_sqrt (by positivity), sqrt_ψn_mul_sqrt_inv hψ hn hm,
            Real.sq_sqrt (by positivity)]; ring
  rw [setIntegral_congr_fun measurableSet_connDomain h_eq,
    integral_add (f := fun c ↦ ν₁ ^ 2 * (hp.ψ c * n c * g c) - 2 * ν₁ * (n c * m c * g c))
      (g := fun c ↦ n c * m c ^ 2 / hp.ψ c * g c)
      ((hψn_int.const_mul (ν₁ ^ 2)).sub (hnm_int.const_mul (2 * ν₁))) hp.inv_integrable,
    integral_sub (f := fun c ↦ ν₁ ^ 2 * (hp.ψ c * n c * g c))
      (g := fun c ↦ 2 * ν₁ * (n c * m c * g c))
      (hψn_int.const_mul (ν₁ ^ 2)) (hnm_int.const_mul (2 * ν₁)),
    integral_const_mul, integral_const_mul, heig.norm_nm] at h_nonneg
  have h_fac :
      ν₁ ^ 2 * (∫ c in connDomain, hp.ψ c * n c * g c) - 2 * ν₁ * 1 +
        (∫ c in connDomain, n c * m c ^ 2 / hp.ψ c * g c) =
      ν₁ * (ν₁ * (∫ c in connDomain, hp.ψ c * n c * g c) - 1) := by
    change ν₁ ^ 2 * (∫ c in connDomain, hp.ψ c * n c * g c) - 2 * ν₁ * 1 + ν₁ = _; ring
  rw [h_fac] at h_nonneg
  linarith [nonneg_of_mul_nonneg_right h_nonneg hν₁]

private lemma integrableOn_weight_mul_u_pow
    {g w n u : ℝ → ℝ} {M_u : ℝ} (k : ℕ) (hg : IsConnectivityDensity g)
    (hw_meas : AEStronglyMeasurable w (volume.restrict connDomain))
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hu_meas : AEStronglyMeasurable u (volume.restrict connDomain))
    (hw_nn : ∀ c ∈ connDomain, 0 ≤ w c) (hn_nn : ∀ c ∈ connDomain, 0 ≤ n c)
    (hu_bdd : ∀ c ∈ connDomain, |u c| ≤ M_u)
    (hwn_int : IntegrableOn (fun c ↦ w c * n c * g c) connDomain volume) :
    IntegrableOn (fun c ↦ w c * n c * u c ^ k * g c) connDomain volume := by
  refine Integrable.mono' (hwn_int.const_mul (M_u ^ k))
    (((hw_meas.mul hn_meas).mul (hu_meas.pow k)).mul hg.integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_connDomain] with c hc
  have := hw_nn c hc; have := hn_nn c hc; have := hg.nonneg c hc
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (hw_nn c hc), abs_of_nonneg (hn_nn c hc), abs_of_nonneg (hg.nonneg c hc)]
  calc w c * n c * |u c| ^ k * g c = (w c * n c * g c) * |u c| ^ k := by ring
    _ ≤ (w c * n c * g c) * M_u ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hu_bdd c hc) k) (by positivity)
    _ = M_u ^ k * (w c * n c * g c) := by ring

/-- **Weighted Poincaré inequality** (`\label{nu}`, Appendix): for any zero-weighted-mean
function $\int_{\mathbb{R}_+} m(c) h(c) g(c)\,\mathrm{d}c = 0$ satisfying
`HasWeightedPoincareBound`, the quadratic relative entropy is controlled by the Dirichlet
dissipation form with spectral gap $\nu_3 = \nu_2 / \nu_1 > 0$. -/
theorem weighted_poincare_inequality
    {B : ℝ → ℝ → ℝ} {g n m h : ℝ → ℝ} {M_u M_n M_B : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hp : HasWeightedPoincareBound B g n m)
    (h_meas : AEStronglyMeasurable h (volume.restrict connDomain))
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hB_meas_c : ∀ c ∈ connDomain, AEStronglyMeasurable (B c) (volume.restrict connDomain))
    (hu_bdd : ∀ c ∈ connDomain, |h c / n c| ≤ M_u)
    (hn_bdd : ∀ c ∈ connDomain, n c ≤ M_n)
    (hB_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ B c c₁)
    (hB_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ ≤ M_B)
    (hψn_int : IntegrableOn (fun c ↦ hp.ψ c * n c * g c) connDomain volume)
    (hfub_rhs : Integrable (Function.uncurry fun c c₁ ↦
      B c c₁ * m c * n c₁ * (h c / n c - h c₁ / n c₁) ^ 2 * g c₁ * g c)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (h_mean : ∫ c in connDomain, m c * h c * g c = 0) :
    poincareSpectralGap B g n m hp.ψ hp.ν₂ *
        (∫ c in connDomain, m c * n c * (h c / n c) ^ 2 * g c) ≤
      ∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (h c / n c - h c₁ / n c₁) ^ 2 * g c₁ * g c := by
  let u : ℝ → ℝ := fun c ↦ h c / n c
  have hu_meas : AEStronglyMeasurable u (volume.restrict connDomain) :=
    h_meas.mul hn_meas.aemeasurable.inv.aestronglyMeasurable
  have hmn_int := integrableOn_mn_of_poincare hg heig hp hn_meas hm_meas hψn_int
  have h_mnu2_int : IntegrableOn (fun c ↦ m c * n c * u c ^ 2 * g c) connDomain volume :=
    integrableOn_weight_mul_u_pow 2 hg hm_meas hn_meas hu_meas
      heig.nonneg_m (fun c hc ↦ (heig.pos_n c hc).le) hu_bdd hmn_int
  have h_mnu_int : IntegrableOn (fun c ↦ m c * n c * u c * g c) connDomain volume := by
    simpa only [pow_one] using integrableOn_weight_mul_u_pow 1 hg hm_meas hn_meas hu_meas
      heig.nonneg_m (fun c hc ↦ (heig.pos_n c hc).le) hu_bdd hmn_int
  have h_ψnu2_int : IntegrableOn (fun c ↦ hp.ψ c * n c * u c ^ 2 * g c) connDomain volume :=
    integrableOn_weight_mul_u_pow 2 hg hp.ψ_meas.aestronglyMeasurable hn_meas
      hu_meas (fun c hc ↦ (hp.ψ_pos c hc).le) (fun c hc ↦ (heig.pos_n c hc).le) hu_bdd hψn_int
  have h_ψnu_int : IntegrableOn (fun c ↦ hp.ψ c * n c * u c * g c) connDomain volume := by
    simpa only [pow_one] using integrableOn_weight_mul_u_pow 1 hg hp.ψ_meas.aestronglyMeasurable
      hn_meas hu_meas (fun c hc ↦ (hp.ψ_pos c hc).le) (fun c hc ↦ (heig.pos_n c hc).le)
      hu_bdd hψn_int
  have h_mnu_int0 : ∫ c in connDomain, m c * n c * u c * g c = 0 := by
    have heq : EqOn (fun c ↦ m c * n c * u c * g c) (fun c ↦ m c * h c * g c) connDomain :=
      fun c hc ↦ by dsimp only [u]; field_simp [(heig.pos_n c hc).ne']
    rw [setIntegral_congr_fun measurableSet_connDomain heq, h_mean]
  let I₀ := ∫ c in connDomain, m c * n c * u c ^ 2 * g c
  let J := ∫ c₁ in connDomain, hp.ψ c₁ * n c₁ * g c₁
  let J₁ := ∫ c₁ in connDomain, hp.ψ c₁ * n c₁ * u c₁ * g c₁
  let J₂ := ∫ c₁ in connDomain, hp.ψ c₁ * n c₁ * u c₁ ^ 2 * g c₁
  let ν₁ := poincareWeightIntegral g n m hp.ψ
  have hν₁ := poincareWeightIntegral_pos hg heig hp.ψ_pos hp.inv_integrable
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_connDomain fun c hc ↦ by
    have := heig.nonneg_m c hc; have := (heig.pos_n c hc).le; have := hg.nonneg c hc; positivity
  have hI₀_le : I₀ ≤ ν₁ * (I₀ * J) := by
    have hCS := one_le_poincareWeightIntegral_mul_weight hg heig hp hn_meas hm_meas hψn_int
    calc I₀ = I₀ * 1 := (mul_one I₀).symm
      _ ≤ I₀ * (ν₁ * J) := mul_le_mul_of_nonneg_left hCS hI₀_nn
      _ = ν₁ * (I₀ * J) := by ring
  have h_inner_id : ∀ c : ℝ,
      (∫ c₁ in connDomain, m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c) =
      ((m c * n c * u c ^ 2 * g c) * J + (-2 * m c * n c * u c * g c) * J₁) +
        (m c * n c * g c) * J₂ := fun c ↦ by
    have heq : (fun c₁ ↦ m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c) =
        (fun c₁ ↦ ((m c * n c * u c ^ 2 * g c) * (hp.ψ c₁ * n c₁ * g c₁) +
          (-2 * m c * n c * u c * g c) * (hp.ψ c₁ * n c₁ * u c₁ * g c₁)) +
          (m c * n c * g c) * (hp.ψ c₁ * n c₁ * u c₁ ^ 2 * g c₁)) := by ext c₁; ring
    rw [heq, integral_add
        (f := fun c₁ ↦ (m c * n c * u c ^ 2 * g c) * (hp.ψ c₁ * n c₁ * g c₁) +
          (-2 * m c * n c * u c * g c) * (hp.ψ c₁ * n c₁ * u c₁ * g c₁))
        (g := fun c₁ ↦ (m c * n c * g c) * (hp.ψ c₁ * n c₁ * u c₁ ^ 2 * g c₁))
        ((hψn_int.const_mul _).add (h_ψnu_int.const_mul _)) (h_ψnu2_int.const_mul _),
      integral_add (f := fun c₁ ↦ (m c * n c * u c ^ 2 * g c) * (hp.ψ c₁ * n c₁ * g c₁))
        (g := fun c₁ ↦ (-2 * m c * n c * u c * g c) * (hp.ψ c₁ * n c₁ * u c₁ * g c₁))
        (hψn_int.const_mul _) (h_ψnu_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have h1 : IntegrableOn (fun c ↦ (m c * n c * u c ^ 2 * g c) * J) connDomain volume :=
    h_mnu2_int.mul_const J
  have h2 : IntegrableOn (fun c ↦ (-2 * m c * n c * u c * g c) * J₁) connDomain volume := by
    have heq : (fun c ↦ (-2 * m c * n c * u c * g c) * J₁) =
        (fun c ↦ (-2 * J₁) * (m c * n c * u c * g c)) := by ext c; ring
    rw [heq]; exact h_mnu_int.const_mul _
  have h3 : IntegrableOn (fun c ↦ (m c * n c * g c) * J₂) connDomain volume :=
    hmn_int.mul_const J₂
  have h12 : IntegrableOn
      (fun c ↦ (m c * n c * u c ^ 2 * g c) * J + (-2 * m c * n c * u c * g c) * J₁)
      connDomain volume := h1.add h2
  have hIJ_le :
      I₀ * J ≤ ∫ c in connDomain, ∫ c₁ in connDomain,
        m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c := by
    simp_rw [h_inner_id]
    rw [integral_add
        (f := fun c ↦ (m c * n c * u c ^ 2 * g c) * J + (-2 * m c * n c * u c * g c) * J₁)
        (g := fun c ↦ (m c * n c * g c) * J₂) h12 h3,
      integral_add (f := fun c ↦ (m c * n c * u c ^ 2 * g c) * J)
        (g := fun c ↦ (-2 * m c * n c * u c * g c) * J₁) h1 h2,
      integral_mul_const, integral_mul_const]
    have hmid : (∫ a in connDomain, -2 * m a * n a * u a * g a) = 0 := by
      have heq : (fun a ↦ -2 * m a * n a * u a * g a) =
          (fun a ↦ (-2 : ℝ) * (m a * n a * u a * g a)) := by ext a; ring
      rw [heq, integral_const_mul, h_mnu_int0, mul_zero]
    rw [hmid, zero_mul, add_zero, integral_mul_const]
    have hJ₂_nn : 0 ≤ J₂ := setIntegral_nonneg measurableSet_connDomain fun c₁ hc₁ ↦ by
      have := (hp.ψ_pos c₁ hc₁).le; have := (heig.pos_n c₁ hc₁).le; have := hg.nonneg c₁ hc₁
      positivity
    have hmn_nn : 0 ≤ ∫ c in connDomain, m c * n c * g c :=
      setIntegral_nonneg measurableSet_connDomain fun c hc ↦ by
        have := heig.nonneg_m c hc; have := (heig.pos_n c hc).le; have := hg.nonneg c hc
        positivity
    nlinarith
  have h_step2 :
      hp.ν₂ * (∫ c in connDomain, ∫ c₁ in connDomain,
        m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c) ≤
      ∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c := by
    have h_outer_int : IntegrableOn (fun c ↦
        ∫ c₁ in connDomain, m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c)
        connDomain volume := by simp_rw [h_inner_id]; exact h12.add h3
    rw [← integral_const_mul]
    refine setIntegral_mono_on (h_outer_int.const_mul hp.ν₂) hfub_rhs.integral_prod_left
      measurableSet_connDomain fun c hc ↦ ?_
    rw [← integral_const_mul]
    have h_in_lhs : IntegrableOn (fun c₁ ↦
        hp.ν₂ * (m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c))
        connDomain volume := by
      have heq : (fun c₁ ↦ hp.ν₂ * (m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c)) =
          (fun c₁ ↦ ((hp.ν₂ * m c * n c * u c ^ 2 * g c) * (hp.ψ c₁ * n c₁ * g c₁) +
            (-2 * hp.ν₂ * m c * n c * u c * g c) * (hp.ψ c₁ * n c₁ * u c₁ * g c₁)) +
            (hp.ν₂ * m c * n c * g c) * (hp.ψ c₁ * n c₁ * u c₁ ^ 2 * g c₁)) := by ext c₁; ring
      rw [heq]
      exact ((hψn_int.const_mul _).add (h_ψnu_int.const_mul _)).add (h_ψnu2_int.const_mul _)
    have h_in_rhs : IntegrableOn (fun c₁ ↦ B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c)
        connDomain volume := by
      have heq : (fun c₁ ↦ B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c) =
          (fun c₁ ↦ (B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c) * g c₁) := by ext c₁; ring
      rw [heq]
      have hmeas_rhs : AEStronglyMeasurable
          (fun c₁ ↦ B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c) (volume.restrict connDomain) :=
        ((((hB_meas_c c hc).mul_const (m c)).mul hn_meas).mul
          (((aestronglyMeasurable_const (b := u c)).sub hu_meas).pow 2)).mul_const (g c)
      refine integrableOn_of_bound_mul_density (C := M_B * m c * M_n * (2 * M_u) ^ 2 * g c) hg
        hmeas_rhs fun c₁ hc₁ ↦ ?_
      have hB0 := hB_nonneg c hc c₁ hc₁; have hm0 := heig.nonneg_m c hc
      have hn1 := (heig.pos_n c₁ hc₁).le; have hg0 := hg.nonneg c hc
      have hMB0 : 0 ≤ M_B := hB0.trans (hB_bdd c hc c₁ hc₁)
      have hMn0 : 0 ≤ M_n := hn1.trans (hn_bdd c₁ hc₁)
      have h1 := hu_bdd c hc; have h2 := hu_bdd c₁ hc₁
      have hdiff : (u c - u c₁) ^ 2 ≤ (2 * M_u) ^ 2 := by
        have habs : |u c - u c₁| ≤ 2 * M_u := (abs_sub (u c) (u c₁)).trans (by linarith)
        have hsq := pow_le_pow_left₀ (abs_nonneg (u c - u c₁)) habs 2
        rwa [sq_abs] at hsq
      rw [abs_of_nonneg (by positivity)]
      calc B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c
          = (B c c₁ * m c) * n c₁ * (u c - u c₁) ^ 2 * g c := by ring
        _ ≤ (M_B * m c) * M_n * (2 * M_u) ^ 2 * g c :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_right (hB_bdd c hc c₁ hc₁) hm0) (hn_bdd c₁ hc₁) hn1
              (mul_nonneg hMB0 hm0)) hdiff (sq_nonneg _)
              (mul_nonneg (mul_nonneg hMB0 hm0) hMn0)) hg0
        _ = M_B * m c * M_n * (2 * M_u) ^ 2 * g c := by ring
    refine setIntegral_mono_on h_in_lhs h_in_rhs measurableSet_connDomain fun c₁ hc₁ ↦ ?_
    have hnonneg : 0 ≤ m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c := by
      have := heig.nonneg_m c hc; have := (heig.pos_n c₁ hc₁).le
      have := hg.nonneg c₁ hc₁; have := hg.nonneg c hc; positivity
    calc hp.ν₂ * (m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c)
        = (hp.ν₂ * hp.ψ c₁ * n c) * (m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c) := by ring
      _ ≤ B c c₁ * (m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c) :=
          mul_le_mul_of_nonneg_right (hp.lower_bound c hc c₁ hc₁) hnonneg
      _ = B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c := by ring
  have h_comb : hp.ν₂ * I₀ ≤ ν₁ * ∫ c in connDomain, ∫ c₁ in connDomain,
      B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c :=
    calc hp.ν₂ * I₀ ≤ hp.ν₂ * (ν₁ * (I₀ * J)) := mul_le_mul_of_nonneg_left hI₀_le hp.ν₂_pos.le
      _ = ν₁ * (hp.ν₂ * (I₀ * J)) := by ring
      _ ≤ ν₁ * (hp.ν₂ * ∫ c in connDomain, ∫ c₁ in connDomain,
            m c * n c * (u c - u c₁) ^ 2 * hp.ψ c₁ * n c₁ * g c₁ * g c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIJ_le hp.ν₂_pos.le) hν₁.le
      _ ≤ ν₁ * ∫ c in connDomain, ∫ c₁ in connDomain,
            B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c :=
          mul_le_mul_of_nonneg_left h_step2 hν₁.le
  rw [poincareSpectralGap_def]
  calc (hp.ν₂ / ν₁) * I₀ = (hp.ν₂ * I₀) / ν₁ := by ring
    _ ≤ (ν₁ * ∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c) / ν₁ :=
        div_le_div_of_nonneg_right h_comb hν₁.le
    _ = ∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * (u c - u c₁) ^ 2 * g c₁ * g c :=
        mul_div_cancel_left₀ _ hν₁.ne'

/-! ### 3. Exponential Relative Entropy Decay (Lemma 1) & Ochrombel Equilibrium (Theorem 2) -/

/-- **Exponential $L^2$ convergence to equilibrium** (`\label{eq:gen.entr}`, Lemma 1): for any
solution $\tilde{p}(t, c)$ of the linear scattering equation and $\rho := \int_{\mathbb{R}_+}
m(c)\tilde{p}(0, c) g(c)\,\mathrm{d}c$, the quadratic relative entropy of $h(t, c) =
\tilde{p}(t, c) - \rho n(c)$ decays exponentially with rate $\nu_3 > 0$. -/
theorem generalRelativeEntropy_exp_decay
    {B : ℝ → ℝ → ℝ} {g n m : ℝ → ℝ} {ptilde : ℝ → ℝ → ℝ} {n₀ M_m M_n M_B t : ℝ}
    (hg : IsConnectivityDensity g) (heig : IsNormalizedEigenpair B g n m)
    (hp : HasWeightedPoincareBound B g n m)
    (h_sol : ∀ s, ∀ c ∈ connDomain,
      HasDerivAt (fun r ↦ ptilde r c) (scatteringRhs B g (ptilde s) c) s)
    (hp_meas : ∀ s, AEStronglyMeasurable (ptilde s) (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hn_meas : AEStronglyMeasurable n (volume.restrict connDomain))
    (hB_meas : AEStronglyMeasurable (Function.uncurry B)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hB_meas_c : ∀ c ∈ connDomain, AEStronglyMeasurable (B c) (volume.restrict connDomain))
    (hp_loc_bdd : ∀ s, ∃ M_p, ∀ r ∈ Metric.ball s 1, ∀ c ∈ connDomain, |ptilde r c| ≤ M_p)
    (hm_bdd : ∀ c ∈ connDomain, m c ≤ M_m)
    (hn₀_pos : 0 < n₀) (hn₀ : ∀ c ∈ connDomain, n₀ ≤ n c) (hn_bdd : ∀ c ∈ connDomain, n c ≤ M_n)
    (hB_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ B c c₁)
    (hB_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ ≤ M_B)
    (hψn_int : IntegrableOn (fun c ↦ hp.ψ c * n c * g c) connDomain volume)
    (ht : 0 ≤ t) :
    let ρ := ∫ c in connDomain, m c * ptilde 0 c * g c
    let ν₃ := poincareSpectralGap B g n m hp.ψ hp.ν₂
    ∫ c in connDomain, m c * n c * ((ptilde t c - ρ * n c) / n c) ^ 2 * g c ≤
      (∫ c in connDomain, m c * n c * ((ptilde 0 c - ρ * n c) / n c) ^ 2 * g c) *
        Real.exp (-ν₃ * t) := by
  intro ρ ν₃
  let h : ℝ → ℝ → ℝ := fun s c ↦ ptilde s c - ρ * n c
  have hMn0 : 0 ≤ M_n := (heig.pos_n 1 zero_lt_one).le.trans (hn_bdd 1 zero_lt_one)
  have hMm0 : 0 ≤ M_m := (heig.nonneg_m 1 zero_lt_one).trans (hm_bdd 1 zero_lt_one)
  have hMB0 : 0 ≤ M_B := (hB_nonneg 1 zero_lt_one 1 zero_lt_one).trans
    (hB_bdd 1 zero_lt_one 1 zero_lt_one)
  have hh_meas : ∀ s, AEStronglyMeasurable (h s) (volume.restrict connDomain) :=
    fun s ↦ (hp_meas s).sub (hn_meas.const_mul ρ)
  have hh_loc_bdd : ∀ s, ∃ M_h, ∀ r ∈ Metric.ball s 1, ∀ c ∈ connDomain, |h r c| ≤ M_h := by
    intro s; obtain ⟨M_p, hM_p⟩ := hp_loc_bdd s
    refine ⟨M_p + |ρ| * M_n, fun r hr c hc ↦ ?_⟩
    dsimp only [h]
    calc |ptilde r c - ρ * n c| ≤ |ptilde r c| + |ρ * n c| := abs_sub _ _
      _ = |ptilde r c| + |ρ| * n c := by rw [abs_mul, abs_of_nonneg (heig.pos_n c hc).le]
      _ ≤ M_p + |ρ| * M_n :=
          add_le_add (hM_p r hr c hc) (mul_le_mul_of_nonneg_left (hn_bdd c hc) (abs_nonneg _))
  have hh_sol : ∀ s, ∀ c ∈ connDomain,
      HasDerivAt (fun r ↦ h r c) (scatteringRhs B g (h s) c) s := by
    intro s c hc
    have hsub_deriv := (h_sol s c hc).sub_const (ρ * n c)
    have hrhs_eq : scatteringRhs B g (h s) c = scatteringRhs B g (ptilde s) c := by
      obtain ⟨M_p, hM_p⟩ := hp_loc_bdd s
      have hint_p : IntegrableOn (fun c₁ ↦ B c c₁ * ptilde s c₁ * g c₁) connDomain volume := by
        refine integrableOn_of_bound_mul_density (C := M_B * M_p) hg
          ((hB_meas_c c hc).mul (hp_meas s)) fun c₁ hc₁ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁)]
        exact mul_le_mul (hB_bdd c hc c₁ hc₁)
          (hM_p s (Metric.mem_ball_self zero_lt_one) c₁ hc₁) (abs_nonneg _) hMB0
      have hint_n : IntegrableOn (fun c₁ ↦ B c c₁ * n c₁ * g c₁) connDomain volume := by
        refine integrableOn_of_bound_mul_density (C := M_B * M_n) hg
          ((hB_meas_c c hc).mul hn_meas) fun c₁ hc₁ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hB_nonneg c hc c₁ hc₁), abs_of_nonneg (heig.pos_n c₁ hc₁).le]
        exact mul_le_mul (hB_bdd c hc c₁ hc₁) (hn_bdd c₁ hc₁) (heig.pos_n c₁ hc₁).le hMB0
      rw [scatteringRhs_def, scatteringRhs_def, scatteringOp_def, scatteringOp_def]
      have h_sub : (∫ c₁ in connDomain, B c c₁ * (ptilde s c₁ - ρ * n c₁) * g c₁) =
          (∫ c₁ in connDomain, B c c₁ * ptilde s c₁ * g c₁) -
            ρ * (∫ c₁ in connDomain, B c c₁ * n c₁ * g c₁) := by
        have heq : (fun c₁ ↦ B c c₁ * (ptilde s c₁ - ρ * n c₁) * g c₁) =
            (fun c₁ ↦ B c c₁ * ptilde s c₁ * g c₁ - ρ * (B c c₁ * n c₁ * g c₁)) := by ext c₁; ring
        rw [heq, integral_sub hint_p (hint_n.const_mul ρ), integral_const_mul]
      rw [h_sub, ← scatteringOp_def (k := n), ← heig.right_eigen c hc]
      dsimp only [h]; ring
    rwa [hrhs_eq]
  have hh_mean : ∀ s : ℝ, ∫ c in connDomain, m c * h s c * g c = 0 := by
    intro s
    rw [scattering_weightedMass_conserved_of_bdd (n₀ := n₀) hg heig hh_sol hh_meas hm_meas
      hn_meas hB_meas hB_meas_c hh_loc_bdd ⟨M_m, hm_bdd⟩ hn₀_pos hn₀ ⟨M_n, hn_bdd⟩
      hB_nonneg ⟨M_B, hB_bdd⟩ s]
    obtain ⟨M_p0, hM_p0⟩ := hp_loc_bdd 0
    have hint1 : IntegrableOn (fun c ↦ m c * ptilde 0 c * g c) connDomain volume := by
      refine integrableOn_of_bound_mul_density (C := M_m * M_p0) hg
        (hm_meas.mul (hp_meas 0)) fun c hc ↦ ?_
      rw [abs_mul, abs_of_nonneg (heig.nonneg_m c hc)]
      exact mul_le_mul (hm_bdd c hc)
        (hM_p0 0 (Metric.mem_ball_self zero_lt_one) c hc) (abs_nonneg _) hMm0
    have hint2 : IntegrableOn (fun c ↦ ρ * (n c * m c * g c)) connDomain volume := by
      refine (integrableOn_of_bound_mul_density (C := M_n * M_m) hg (hn_meas.mul hm_meas)
        fun c hc ↦ ?_).const_mul ρ
      dsimp only [Pi.mul_apply]
      rw [abs_of_nonneg (mul_nonneg (heig.pos_n c hc).le (heig.nonneg_m c hc))]
      exact mul_le_mul (hn_bdd c hc) (hm_bdd c hc) (heig.nonneg_m c hc) hMn0
    have heq0 : (fun c ↦ m c * h 0 c * g c) =
        (fun c ↦ m c * ptilde 0 c * g c - ρ * (n c * m c * g c)) := by ext c; dsimp only [h]; ring
    rw [heq0, integral_sub hint1 hint2, integral_const_mul, heig.norm_nm]
    dsimp only [ρ]; ring
  let E : ℝ → ℝ := fun s ↦ ∫ c in connDomain, m c * n c * (h s c / n c) ^ 2 * g c
  have h_gronwall_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ E r * Real.exp (ν₃ * r))
        (((-∫ c in connDomain, ∫ c₁ in connDomain,
          B c c₁ * m c * n c₁ * (h s c / n c - h s c₁ / n c₁) ^ 2 * g c₁ * g c) +
          ν₃ * E s) * Real.exp (ν₃ * s)) s := fun s ↦ by
    have hE := quadraticRelativeEntropy_hasDerivAt (t₀ := s) (n₀ := n₀) hg heig hh_sol hh_meas
      hm_meas hn_meas hB_meas hB_meas_c hh_loc_bdd ⟨M_m, hm_bdd⟩ hn₀_pos hn₀ ⟨M_n, hn_bdd⟩
      hB_nonneg ⟨M_B, hB_bdd⟩
    have hexp : HasDerivAt (fun r ↦ Real.exp (ν₃ * r)) (Real.exp (ν₃ * s) * ν₃) s := by
      simpa using ((hasDerivAt_id s).const_mul ν₃).exp
    convert hE.mul hexp using 1; ring
  have h_gronwall_nonpos : ∀ s : ℝ,
      ((-∫ c in connDomain, ∫ c₁ in connDomain,
        B c c₁ * m c * n c₁ * (h s c / n c - h s c₁ / n c₁) ^ 2 * g c₁ * g c) +
        ν₃ * E s) * Real.exp (ν₃ * s) ≤ 0 := fun s ↦ by
    obtain ⟨M_hs, hM_hs⟩ := hh_loc_bdd s
    have hM_hs0 : 0 ≤ M_hs := (abs_nonneg (h s 1)).trans
      (hM_hs s (Metric.mem_ball_self zero_lt_one) 1 zero_lt_one)
    have hu_bdd : ∀ c ∈ connDomain, |h s c / n c| ≤ M_hs / n₀ := fun c hc ↦ by
      rw [abs_div, abs_of_nonneg (heig.pos_n c hc).le]
      exact div_le_div₀ hM_hs0 (hM_hs s (Metric.mem_ball_self zero_lt_one) c hc) hn₀_pos (hn₀ c hc)
    have hfub_rhs := integrable_quad_diff_prod (n₀ := n₀) hg heig (hh_meas s) hm_meas hn_meas
      hB_meas (hM_hs s (Metric.mem_ball_self zero_lt_one)) hm_bdd hn₀_pos hn₀ hn_bdd
      hB_nonneg hB_bdd
    have hpoinc := weighted_poincare_inequality (M_u := M_hs / n₀) (M_n := M_n) (M_B := M_B)
      hg heig hp (hh_meas s) hn_meas hm_meas hB_meas_c hu_bdd hn_bdd hB_nonneg hB_bdd
      hψn_int hfub_rhs (hh_mean s)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have h_le0 : E t * Real.exp (ν₃ * t) ≤ E 0 * Real.exp (ν₃ * 0) :=
    image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (fun s _ ↦ (h_gronwall_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (h_gronwall_deriv s).hasDerivWithinAt) le_rfl continuousOn_const
      (fun _ _ ↦ hasDerivWithinAt_const _ _ _) (fun s _ ↦ h_gronwall_nonpos s)
      (right_mem_Icc.mpr ht)
  rw [mul_zero, Real.exp_zero, mul_one] at h_le0
  calc E t = (E t * Real.exp (ν₃ * t)) * Real.exp (-ν₃ * t) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
    _ ≤ E 0 * Real.exp (-ν₃ * t) := mul_le_mul_of_nonneg_right h_le0 (Real.exp_pos _).le

/-- **Theorem 2**: for the Ochrombel simplified model ($n \equiv 1$) with
initial conditional fraction $\tilde{p}(0, c) = p_0(c) / g(c)$, the asymptotic equilibrium is
$\tilde{p}^\infty = \rho := \int_{\mathbb{R}_+} m(c) p_0(c)\,\mathrm{d}c$, with exponential
$L^2(m g)$ decay, stationarity of $\rho$, kinetic stationary mass partition $\rho g(c) +
(1 - \rho)g(c) = g(c)$, and conservation $m \equiv 1$, $\rho = \int_{\mathbb{R}_+}
p_0(c)\,\mathrm{d}c$ when $B$ is symmetric. -/
theorem ochrombel_asymptotic_equilibrium
    {B : ℝ → ℝ → ℝ} {g m p₀ : ℝ → ℝ} {ptilde : ℝ → ℝ → ℝ} {M_m M_B t : ℝ}
    (hg : IsConnectivityDensity g) (hg_pos : ∀ c ∈ connDomain, 0 < g c)
    (heig : IsNormalizedEigenpair B g (fun _ ↦ 1) m)
    (hp : HasWeightedPoincareBound B g (fun _ ↦ 1) m)
    (hp₀ : ∀ c ∈ connDomain, ptilde 0 c = p₀ c / g c)
    (h_sol : ∀ s, ∀ c ∈ connDomain,
      HasDerivAt (fun r ↦ ptilde r c) (scatteringRhs B g (ptilde s) c) s)
    (hp_meas : ∀ s, AEStronglyMeasurable (ptilde s) (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable m (volume.restrict connDomain))
    (hB_meas : AEStronglyMeasurable (Function.uncurry B)
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hB_meas_c : ∀ c ∈ connDomain, AEStronglyMeasurable (B c) (volume.restrict connDomain))
    (hp_loc_bdd : ∀ s, ∃ M_p, ∀ r ∈ Metric.ball s 1, ∀ c ∈ connDomain, |ptilde r c| ≤ M_p)
    (hm_bdd : ∀ c ∈ connDomain, m c ≤ M_m)
    (hB_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ B c c₁)
    (hB_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ ≤ M_B)
    (hψ_int : IntegrableOn (fun c ↦ hp.ψ c * 1 * g c) connDomain volume)
    (ht : 0 ≤ t) :
    let ρ := ∫ c in connDomain, m c * p₀ c
    let ν₃ := poincareSpectralGap B g (fun _ ↦ 1) m hp.ψ hp.ν₂
    (∫ c in connDomain, m c * (ptilde t c - ρ) ^ 2 * g c ≤
      (∫ c in connDomain, m c * (ptilde 0 c - ρ) ^ 2 * g c) * Real.exp (-ν₃ * t)) ∧
    (∀ c : ℝ, scatteringRhs B g (fun _ ↦ ρ) c = 0) ∧
    (∀ c : ℝ, ρ * g c + (1 - ρ) * g c = g c) ∧
    ((∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, B c c₁ = B c₁ c) →
      IsNormalizedEigenpair B g (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    ((m = fun _ ↦ 1) → ρ = ∫ c in connDomain, p₀ c) := by
  intro ρ ν₃
  have hρ_eq : ρ = ∫ c in connDomain, m c * ptilde 0 c * g c :=
    setIntegral_congr_fun measurableSet_connDomain fun c hc ↦ by
      rw [hp₀ c hc]; field_simp [(hg_pos c hc).ne']
  have hdecay := generalRelativeEntropy_exp_decay (n₀ := 1) (M_n := 1) hg heig hp h_sol hp_meas
    hm_meas aestronglyMeasurable_const hB_meas hB_meas_c hp_loc_bdd hm_bdd zero_lt_one
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hB_nonneg hB_bdd hψ_int ht
  dsimp only at hdecay; rw [← hρ_eq] at hdecay
  refine ⟨by simpa only [mul_one, div_one] using hdecay, fun c ↦ scatteringRhs_const B g ρ c,
    fun c ↦ by ring, fun hsymm ↦ isNormalizedEigenpair_one_of_symm hg hsymm, fun hm1 ↦ ?_⟩
  subst hm1; dsimp only [ρ]; simp only [one_mul]

/-! ### 4. Section 3.2: Continuous Opinion Model -/

/-- Effective binary compromise kernel $BK(c, c_*) := B(c, c_*) K(c, c_*)$ for the continuous
opinion model. -/
def continuousOpinionKernel (B K : ℝ → ℝ → ℝ) (c c₁ : ℝ) : ℝ := B c c₁ * K c c₁

/-- Unfolding lemma for `continuousOpinionKernel`. -/
lemma continuousOpinionKernel_def (B K : ℝ → ℝ → ℝ) (c c₁ : ℝ) :
    continuousOpinionKernel B K c c₁ = B c c₁ * K c c₁ := rfl

/-- Right-hand side of the continuous-opinion mean evolution equation:
$(\mathcal{T}_{BK} m_w)(c) - \Gamma_{BK}(c) m_w(c)$. -/
noncomputable def continuousOpinionRhs (B K : ℝ → ℝ → ℝ) (g mw : ℝ → ℝ) (c : ℝ) : ℝ :=
  scatteringRhs (continuousOpinionKernel B K) g mw c

/-- Unfolding lemma for `continuousOpinionRhs`. -/
lemma continuousOpinionRhs_def (B K : ℝ → ℝ → ℝ) (g mw : ℝ → ℝ) (c : ℝ) :
    continuousOpinionRhs B K g mw c = scatteringRhs (continuousOpinionKernel B K) g mw c := rfl

/-- Derivation of the linear scattering right-hand side from the weak binary
collision integral for $\phi(w) = w$ under the factorization
$f(w, c) = g(c) h_c(w)$ with $\int_{[-1, 1]} h_c(w)\,\mathrm{d}w = 1$ and $m_w(c) =
\int_{[-1, 1]} w h_c(w)\,\mathrm{d}w$. -/
theorem continuous_opinion_weak_to_scatteringRhs
    {B K : ℝ → ℝ → ℝ} {g mw : ℝ → ℝ} {h f : ℝ → ℝ → ℝ} {ν c : ℝ}
    (hν : ν ≠ 0) (hc : c ∈ connDomain)
    (hf : ∀ x ∈ connDomain, ∀ w ∈ Icc (-1 : ℝ) 1, f w x = g x * h x w)
    (hh_int : ∀ x ∈ connDomain, IntegrableOn (h x) (Icc (-1 : ℝ) 1) volume)
    (hh_w_int : ∀ x ∈ connDomain, IntegrableOn (fun w ↦ w * h x w) (Icc (-1 : ℝ) 1) volume)
    (hh_mass : ∀ x ∈ connDomain, ∫ w in Icc (-1 : ℝ) 1, h x w = 1)
    (hmw : ∀ x ∈ connDomain, mw x = ∫ w in Icc (-1 : ℝ) 1, w * h x w)
    (h_int₁ : IntegrableOn (fun c₁ ↦ continuousOpinionKernel B K c c₁ * mw c₁ * g c₁)
      connDomain volume)
    (h_int₂ : IntegrableOn (fun c₁ ↦ continuousOpinionKernel B K c c₁ * g c₁)
      connDomain volume) :
    ν⁻¹ * ∫ c₁ in connDomain, ∫ w in Icc (-1 : ℝ) 1, ∫ w₁ in Icc (-1 : ℝ) 1,
        B c c₁ * ((w - ν * K c c₁ * (w - w₁)) - w) * f w c * f w₁ c₁ =
      g c * continuousOpinionRhs B K g mw c := by
  have h_inner_c₁ : ∀ c₁ ∈ connDomain,
      (∫ w in Icc (-1 : ℝ) 1, ∫ w₁ in Icc (-1 : ℝ) 1,
        B c c₁ * ((w - ν * K c c₁ * (w - w₁)) - w) * f w c * f w₁ c₁) =
      ν * g c * (continuousOpinionKernel B K c c₁ * (mw c₁ - mw c) * g c₁) := by
    intro c₁ hc₁
    have h_w : ∀ w ∈ Icc (-1 : ℝ) 1,
        (∫ w₁ in Icc (-1 : ℝ) 1,
          B c c₁ * ((w - ν * K c c₁ * (w - w₁)) - w) * f w c * f w₁ c₁) =
        (ν * B c c₁ * K c c₁ * g c * g c₁) * (mw c₁ * h c w - w * h c w) := by
      intro w hw
      have heq :
          EqOn (fun w₁ ↦ B c c₁ * ((w - ν * K c c₁ * (w - w₁)) - w) * f w c * f w₁ c₁)
            (fun w₁ ↦ (ν * B c c₁ * K c c₁ * g c * g c₁) *
              ((w₁ * h c₁ w₁) * h c w - h c₁ w₁ * (w * h c w))) (Icc (-1 : ℝ) 1) :=
        fun w₁ hw₁ ↦ by dsimp only; rw [hf c hc w hw, hf c₁ hc₁ w₁ hw₁]; ring
      rw [setIntegral_congr_fun measurableSet_Icc heq, integral_const_mul,
        integral_sub ((hh_w_int c₁ hc₁).mul_const _) ((hh_int c₁ hc₁).mul_const _),
        integral_mul_const, integral_mul_const, ← hmw c₁ hc₁, hh_mass c₁ hc₁]; ring
    rw [setIntegral_congr_fun measurableSet_Icc h_w, integral_const_mul,
      integral_sub ((hh_int c hc).const_mul _) (hh_w_int c hc),
      integral_const_mul, hh_mass c hc, ← hmw c hc, continuousOpinionKernel_def]; ring
  rw [setIntegral_congr_fun measurableSet_connDomain h_inner_c₁, integral_const_mul,
    continuousOpinionRhs_def, scatteringRhs_eq_sub_integral h_int₁ h_int₂]
  field_simp [hν]

/-- **Assumption 4 implies Assumption 3** for the effective kernel $BK(c, c_*) =
B(c, c_*) K(c, c_*)$. -/
theorem Assumption4.toAssumption3 {B K : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (h4 : Assumption4 B K g) :
    Assumption3 (continuousOpinionKernel B K) g where
  pos c hc c₁ hc₁ := mul_pos (h4.pos_B c hc c₁ hc₁) (h4.pos_K c hc c₁ hc₁)
  mem_Linf := h4.mem_Linf

/-- $L^2(\mu)$-adjoint symmetry of the continuous-opinion scattering operator $\mathcal{T}_{BK}$
and its adjoint $\mathcal{T}_{BK}^*$. -/
theorem continuousOpinionOp_adjoint_symm
    {B K : ℝ → ℝ → ℝ} {g k mBK : ℝ → ℝ}
    (hfub : Integrable (Function.uncurry fun c c₁ ↦
      continuousOpinionKernel B K c c₁ * k c₁ * mBK c * g c₁ * g c)
      ((volume.restrict connDomain).prod (volume.restrict connDomain))) :
    (∫ c in connDomain, scatteringOp (continuousOpinionKernel B K) g k c * mBK c * g c) =
      ∫ c in connDomain, k c * scatteringAdjointOp (continuousOpinionKernel B K) g mBK c * g c :=
  scatteringOp_adjoint_symm hfub

/-- Weighted mean-opinion conservation $\int_{\mathbb{R}_+} m^{BK}(c) m_w(t, c)
g(c)\,\mathrm{d}c = \int_{\mathbb{R}_+} m^{BK}(c) m_w(0, c) g(c)\,\mathrm{d}c$ under a
normalized eigenpair $(n^{BK}, m^{BK})$. -/
theorem continuousOpinion_weighted_mean_conserved
    {B K : ℝ → ℝ → ℝ} {g nBK mBK : ℝ → ℝ} {mw : ℝ → ℝ → ℝ} {n₀ : ℝ}
    (hg : IsConnectivityDensity g)
    (heig : IsNormalizedEigenpair (continuousOpinionKernel B K) g nBK mBK)
    (hmw_sol : ∀ t, ∀ c ∈ connDomain,
      HasDerivAt (fun s ↦ mw s c) (continuousOpinionRhs B K g (mw t) c) t)
    (hmw_meas : ∀ t, AEStronglyMeasurable (mw t) (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable mBK (volume.restrict connDomain))
    (hn_meas : AEStronglyMeasurable nBK (volume.restrict connDomain))
    (hBK_meas : AEStronglyMeasurable (Function.uncurry (continuousOpinionKernel B K))
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hBK_meas_c : ∀ c ∈ connDomain,
      AEStronglyMeasurable (continuousOpinionKernel B K c) (volume.restrict connDomain))
    (hmw_loc_bdd : ∀ t₀, ∃ M_w, ∀ t ∈ Metric.ball t₀ 1, ∀ c ∈ connDomain, |mw t c| ≤ M_w)
    (hm_bdd : ∃ M_m, ∀ c ∈ connDomain, mBK c ≤ M_m)
    (hn₀_pos : 0 < n₀) (hn₀ : ∀ c ∈ connDomain, n₀ ≤ nBK c)
    (hn_bdd : ∃ M_n, ∀ c ∈ connDomain, nBK c ≤ M_n)
    (hBK_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ continuousOpinionKernel B K c c₁)
    (hBK_bdd : ∃ M_BK, ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, continuousOpinionKernel B K c c₁ ≤ M_BK)
    (t : ℝ) :
    (∫ c in connDomain, mBK c * mw t c * g c) = ∫ c in connDomain, mBK c * mw 0 c * g c :=
  scattering_weightedMass_conserved_of_bdd hg heig hmw_sol hmw_meas hm_meas hn_meas hBK_meas
    hBK_meas_c hmw_loc_bdd hm_bdd hn₀_pos hn₀ hn_bdd hBK_nonneg hBK_bdd t

/-- **Theorem 3 (`\label{thm5}` / `\label{rho_cont}`)**: for the continuous opinion model with
$n^{BK} \equiv 1$, the mean opinion profile $m_w(t, c)$ converges exponentially in
$L^2(m^{BK} g)$ to the constant stationary state $\rho_w := \int_{\mathbb{R}_+} m^{BK}(c)
m_w(0, c) g(c)\,\mathrm{d}c$. Moreover, total mean opinion $M_w$ is conserved whenever $m_w$
is independent of $c$ or whenever $BK$ is symmetric ($m^{BK} \equiv 1$). -/
theorem continuous_opinion_asymptotic_equilibrium
    {B K : ℝ → ℝ → ℝ} {g mBK : ℝ → ℝ} {mw : ℝ → ℝ → ℝ} {M_m M_BK t : ℝ}
    (hg : IsConnectivityDensity g) (h4 : Assumption4 B K g)
    (heig : IsNormalizedEigenpair (continuousOpinionKernel B K) g (fun _ ↦ 1) mBK)
    (hp : HasWeightedPoincareBound (continuousOpinionKernel B K) g (fun _ ↦ 1) mBK)
    (hmw_sol : ∀ s, ∀ c ∈ connDomain,
      HasDerivAt (fun r ↦ mw r c) (continuousOpinionRhs B K g (mw s) c) s)
    (hmw_meas : ∀ s, AEStronglyMeasurable (mw s) (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable mBK (volume.restrict connDomain))
    (hBK_meas : AEStronglyMeasurable (Function.uncurry (continuousOpinionKernel B K))
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hBK_meas_c : ∀ c ∈ connDomain,
      AEStronglyMeasurable (continuousOpinionKernel B K c) (volume.restrict connDomain))
    (hmw_loc_bdd : ∀ s, ∃ M_w, ∀ r ∈ Metric.ball s 1, ∀ c ∈ connDomain, |mw r c| ≤ M_w)
    (hm_bdd : ∀ c ∈ connDomain, mBK c ≤ M_m)
    (hBK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, continuousOpinionKernel B K c c₁ ≤ M_BK)
    (hψ_int : IntegrableOn (fun c ↦ hp.ψ c * 1 * g c) connDomain volume)
    (ht : 0 ≤ t) :
    let ρw := ∫ c in connDomain, mBK c * mw 0 c * g c
    let ν₃ := poincareSpectralGap (continuousOpinionKernel B K) g (fun _ ↦ 1) mBK hp.ψ hp.ν₂
    (∫ c in connDomain, mBK c * (mw t c - ρw) ^ 2 * g c ≤
      (∫ c in connDomain, mBK c * (mw 0 c - ρw) ^ 2 * g c) * Real.exp (-ν₃ * t)) ∧
    (∀ c : ℝ, continuousOpinionRhs B K g (fun _ ↦ ρw) c = 0) ∧
    ((∃ mBar : ℝ → ℝ, ∀ s, ∀ c ∈ connDomain, mw s c = mBar s) →
      totalMeanOpinion (mw t) g = totalMeanOpinion (mw 0) g) ∧
    ((mBK = fun _ ↦ 1) →
      ρw = totalMeanOpinion (mw 0) g ∧
      totalMeanOpinion (mw t) g = totalMeanOpinion (mw 0) g) := by
  intro ρw ν₃
  have hBK_nonneg : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 ≤ continuousOpinionKernel B K c c₁ :=
    fun c hc c₁ hc₁ ↦ (h4.toAssumption3.pos c hc c₁ hc₁).le
  have hdecay := generalRelativeEntropy_exp_decay (n₀ := 1) (M_n := 1) hg heig hp hmw_sol hmw_meas
    hm_meas aestronglyMeasurable_const hBK_meas hBK_meas_c hmw_loc_bdd hm_bdd zero_lt_one
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hBK_nonneg hBK_bdd hψ_int ht
  dsimp only at hdecay
  refine ⟨by simpa only [mul_one, div_one] using hdecay,
    fun c ↦ scatteringRhs_const _ g ρw c, ?_, ?_⟩
  · rintro ⟨mBar, hmBar⟩
    have hmBar_deriv : ∀ s : ℝ, HasDerivAt mBar 0 s := fun s ↦ by
      have h1 := hmw_sol s 1 zero_lt_one
      have h_rhs0 : continuousOpinionRhs B K g (mw s) 1 = 0 := by
        rw [continuousOpinionRhs_def, scatteringRhs_def, scatteringOp_def, scatteringRate_def]
        have h_in : EqOn (fun c₁ ↦ continuousOpinionKernel B K 1 c₁ * mw s c₁ * g c₁)
            (fun c₁ ↦ mBar s * (continuousOpinionKernel B K 1 c₁ * g c₁)) connDomain :=
          fun c₁ hc₁ ↦ by dsimp only; rw [hmBar s c₁ hc₁]; ring
        rw [setIntegral_congr_fun measurableSet_connDomain h_in, integral_const_mul,
          hmBar s 1 zero_lt_one]; ring
      rwa [show (fun r ↦ mw r 1) = mBar from funext fun r ↦ hmBar r 1 zero_lt_one, h_rhs0] at h1
    have htot : ∀ s : ℝ, totalMeanOpinion (mw s) g = mBar s := fun s ↦ by
      change ∫ c in connDomain, mw s c * g c = mBar s
      have heq : EqOn (fun c ↦ mw s c * g c) (fun c ↦ mBar s * g c) connDomain :=
        fun c hc ↦ by dsimp only; rw [hmBar s c hc]
      rw [setIntegral_congr_fun measurableSet_connDomain heq, integral_const_mul,
        hg.integral_eq_one, mul_one]
    rw [htot t, htot 0]
    exact is_const_of_deriv_eq_zero (fun s ↦ (hmBar_deriv s).differentiableAt)
      (fun s ↦ (hmBar_deriv s).deriv) t 0
  · intro hm1
    have hcons := continuousOpinion_weighted_mean_conserved (n₀ := 1) hg heig hmw_sol hmw_meas
      hm_meas aestronglyMeasurable_const hBK_meas hBK_meas_c hmw_loc_bdd ⟨M_m, hm_bdd⟩
      zero_lt_one (fun _ _ ↦ le_rfl) ⟨1, fun _ _ ↦ le_rfl⟩ hBK_nonneg ⟨M_BK, hBK_bdd⟩ t
    subst hm1
    have hcons' : (∫ c in connDomain, mw t c * g c) = ∫ c in connDomain, mw 0 c * g c := by
      simpa only [one_mul] using hcons
    refine ⟨?_, hcons'⟩
    dsimp only [ρw]; simp only [one_mul]; rfl

end Papers.arxiv_2407_03375
