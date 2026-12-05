module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka, M. Zafar, "Intrinsic phenomena of
   delta shock waves in a more realistic Chaplygin Aw-Rascle model", arXiv:2406.12318,
   https://arxiv.org/abs/2406.12318, DOI: https://doi.org/10.1080/00036811.2025.2537681.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12318.RiemannSolution
public import PaperLib.Analysis.ConservationLaw.DeltaLimit

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing-Pressure Limit $(a, A) \to (0^+, 0^+)$, Delta-Shock Formation, and Non-Vacuum

This module formalizes Section 3 of Priyanka and M. Zafar (`arXiv:2406.12318`):

1. Subdivision of Region $I$ into $I(a)$ ($\upsilon_r \le \upsilon_l - B/\varrho_l^\kappa$) and
   $I(b)$ ($\upsilon_l - B/\varrho_l^\kappa < \upsilon_r < \upsilon_l$) (Figure 3).
2. In Region $I(a)$ as $(a, A) \to (0^+, 0^+)$:
   * Lemma 3.1 (`\ref{l1}`): $\lim_{a, A \to 0^+} \varrho_* = +\infty$.
   * Lemma 3.2 (`\ref{l6}`): $\lim_{a, A \to 0^+} A(\varrho_*/(1-a\varrho_*))^\Gamma =
     \upsilon_l - \upsilon_r - B/\varrho_l^\kappa$.
   * Lemma 3.3 (`\ref{l2}`):
     $\lim_{a, A \to 0^+} \sigma_1 = \lim_{a, A \to 0^+} \sigma_2 = \upsilon_r$.
   * Lemma 3.4 (`\ref{l3}`, `\eqref{p17}`): $\lim_{a, A \to 0^+} \int_{\sigma_1}^{\sigma_2}
     \varrho_*\,d\zeta = \varrho_l(\upsilon_l - \upsilon_r) \neq 0$.
   * Theorem 3.5 (`\eqref{p20}`, `\eqref{p25}`, `\eqref{p26}`, `\eqref{p27}`): pointwise velocity
     convergence, vanishing of the intermediate flux integral, 1D self-similar weak convergence to
     $H(\zeta - \upsilon_r) + \varrho_l(\upsilon_l - \upsilon_r)\delta_{\upsilon_r}$, and 2D
     spacetime distributional convergence to $H(x - \upsilon_r t) + w(t)\delta_{x = \upsilon_r t}$
     with Dirac weight $w(t) = \varrho_l(\upsilon_l - \upsilon_r)t$.
3. In Region $I(b)$ (`\eqref{p28}`–`\eqref{p30}`): $\varrho_*$ remains uniformly bounded and
   converges to a finite positive density, so no $\delta$-shock forms.
4. In Region $II$ (`\eqref{p31}`–`\eqref{p33}`): $\varrho_*$ is bounded uniformly away from $0$,
   so no vacuum forms as $(a, A) \to (0^+, 0^+)$.

## Main declarations

* `Papers.arxiv_2406_12318.InRegionIa`, `Papers.arxiv_2406_12318.InRegionIb`: phase-plane
  subregions of Region $I$ (Figure 3).
* `Papers.arxiv_2406_12318.vanishingFilter`, `Papers.arxiv_2406_12318.paramOf`: filter
  $(a, A) \to (0^+, 0^+)$ and parameter bundle constructor.
* `Papers.arxiv_2406_12318.tendsto_intermediateDensity_atTop`: Lemma 3.1 (`\ref{l1}`).
* `Papers.arxiv_2406_12318.tendsto_repulsivePressure_of_regionIa`: Lemma 3.2 (`\ref{l6}`).
* `Papers.arxiv_2406_12318.tendsto_shockSpeed_and_contactSpeed`: Lemma 3.3 (`\ref{l2}`).
* `Papers.arxiv_2406_12318.tendsto_shockLayerMass`: Lemma 3.4 (`\ref{l3}`).
* `Papers.arxiv_2406_12318.deltaShock_velocity_pointwise_limit`,
  `Papers.arxiv_2406_12318.deltaShock_intermediate_flux_tendsto_zero`,
  `Papers.arxiv_2406_12318.deltaShock_weak_1d_limit`,
  `Papers.arxiv_2406_12318.deltaShock_spacetime_limit`,
  `Papers.arxiv_2406_12318.deltaShock_spacetime_testFunction_limit`: Theorem 3.5.
* `Papers.arxiv_2406_12318.intermediateDensity_bounded_of_regionIb`: Case (ii) finite density
  bound in Region $I(b)$ (`\eqref{p30}`).
* `Papers.arxiv_2406_12318.intermediateDensity_pos_lowerBound_regionII`,
  `Papers.arxiv_2406_12318.not_tendsto_intermediateDensity_zero_regionII`: non-vacuum property
  in Region $II$ (`\eqref{p33}`).

## Source correspondence

* `Aw_Rascle_Delta_Shock.tex` (`arXiv:2406.12318`):
  * Figure 3 (`\ref{Fig.5}`): `InRegionIa`, `InRegionIb`.
  * Lemma `\ref{l1}`: `tendsto_intermediateDensity_atTop`.
  * Lemma `\ref{l6}`: `tendsto_repulsivePressure_of_regionIa`.
  * Lemma `\ref{l2}`: `tendsto_shockSpeed_and_contactSpeed`.
  * Lemma `\ref{l3}` (`\eqref{p17}`–`\eqref{p19}`): `tendsto_shockLayerMass`.
  * Theorem 3.5 (`\eqref{p20}`–`\eqref{p27}`): `deltaShock_velocity_pointwise_limit`,
    `deltaShock_intermediate_flux_tendsto_zero`, `deltaShock_weak_1d_limit`,
    `deltaShock_spacetime_limit`, `deltaShock_spacetime_testFunction_limit`.
  * Section 3.1 Case (ii) (`\eqref{p28}`–`\eqref{p30}`):
    `intermediateDensity_bounded_of_regionIb`.
  * Section 3.2 (`\eqref{p31}`–`\eqref{p33}`):
    `intermediateDensity_pos_lowerBound_regionII`,
    `not_tendsto_intermediateDensity_zero_regionII`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_12318

open Filter MeasureTheory Set Topology

/-! ### 1. Subregions $I(a)$, $I(b)$ and Vanishing-Parameter Family $(a, A) \to (0^+, 0^+)$ -/

section VanishingFamily

/-- Subregion $I(a) = \{(\varrho, \upsilon) \mid 0 \le \upsilon \le
\upsilon_l - B/\varrho_l^\kappa\}$ of Region $I$ (Figure 3), where a delta shock forms as
$(a, A) \to (0^+, 0^+)$. -/
def InRegionIa (B κ ρₗ vₗ ρᵣ vᵣ : ℝ) : Prop :=
  0 < ρₗ ∧ 0 < ρᵣ ∧ 0 ≤ vᵣ ∧ vᵣ ≤ vₗ - B / ρₗ ^ κ

theorem inRegionIa_def (B κ ρₗ vₗ ρᵣ vᵣ : ℝ) :
    InRegionIa B κ ρₗ vₗ ρᵣ vᵣ =
      (0 < ρₗ ∧ 0 < ρᵣ ∧ 0 ≤ vᵣ ∧ vᵣ ≤ vₗ - B / ρₗ ^ κ) := rfl

/-- Subregion $I(b) = \{(\varrho, \upsilon) \mid \upsilon_l - B/\varrho_l^\kappa < \upsilon <
\upsilon_l\}$ of Region $I$ (Figure 3), where $\varrho_*$ converges to a finite limit as
$(a, A) \to (0^+, 0^+)$. -/
def InRegionIb (B κ ρₗ vₗ ρᵣ vᵣ : ℝ) : Prop :=
  0 < ρₗ ∧ 0 < ρᵣ ∧ 0 ≤ vᵣ ∧ vₗ - B / ρₗ ^ κ < vᵣ ∧ vᵣ < vₗ

theorem inRegionIb_def (B κ ρₗ vₗ ρᵣ vᵣ : ℝ) :
    InRegionIb B κ ρₗ vₗ ρᵣ vᵣ =
      (0 < ρₗ ∧ 0 < ρᵣ ∧ 0 ≤ vᵣ ∧ vₗ - B / ρₗ ^ κ < vᵣ ∧ vᵣ < vₗ) := rfl

/-- Filter $(a, A) \to (0^+, 0^+)$ governing the vanishing-pressure limit `\eqref{p3}`. -/
def vanishingFilter : Filter (ℝ × ℝ) :=
  𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)

/-- Construct `ModelParams` from fixed $(B, \Gamma, \kappa)$ and varying $(a, A)$, preserving
$B, \Gamma, \kappa$ identically across all $q = (a, A) \in \mathbb{R}^2$. -/
def paramOf (B Γ κ : ℝ) (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3)
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (q : ℝ × ℝ) : ModelParams where
  a := if 0 < q.1 then q.1 else 1 / 2
  A := if 0 < q.2 then q.2 else 1
  B := B
  Γ := Γ
  κ := κ
  ha := by split_ifs with h <;> [exact h; norm_num]
  hA := by split_ifs with h <;> [exact h; norm_num]
  hB := hB
  hΓ_lo := hΓ₁
  hΓ_hi := hΓ₃
  hκ_lo := hκ₀
  hκ_hi := hκ₁

private lemma eventually_paramOf_pos {B Γ κ : ℝ} (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3)
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∀ᶠ q : ℝ × ℝ in vanishingFilter,
      0 < q.1 ∧ 0 < q.2 ∧
        (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q).a = q.1 ∧
        (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q).A = q.2 := by
  have ha : ∀ᶠ q : ℝ × ℝ in vanishingFilter, 0 < q.1 :=
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))).eventually self_mem_nhdsWithin
  have hA : ∀ᶠ q : ℝ × ℝ in vanishingFilter, 0 < q.2 :=
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))).eventually self_mem_nhdsWithin
  filter_upwards [ha, hA] with q hq1 hq2
  exact ⟨hq1, hq2, by simp [paramOf, hq1], by simp [paramOf, hq2]⟩

private lemma eventually_paramOf_mul_lt_one {B Γ κ ρ : ℝ} (hB : 0 < B) (hΓ₁ : 1 ≤ Γ)
    (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) :
    ∀ᶠ q : ℝ × ℝ in vanishingFilter,
      (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q).a * ρ < 1 := by
  have hq1 : Tendsto (fun q : ℝ × ℝ ↦ q.1) vanishingFilter (𝓝 0) :=
    tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
  have ha_lt : ∀ᶠ q : ℝ × ℝ in vanishingFilter, q.1 < 1 / ρ :=
    hq1.eventually (Iio_mem_nhds (one_div_pos.mpr hρ))
  filter_upwards [eventually_paramOf_pos hB hΓ₁ hΓ₃ hκ₀ hκ₁, ha_lt] with q ⟨_, _, hpa, _⟩ hlt
  rw [hpa]
  exact (lt_div_iff₀ hρ).mp hlt

private lemma eventually_inRegionI_of_regionIa {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ) :
    ∀ᶠ q : ℝ × ℝ in vanishingFilter,
      InRegionI (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ ρᵣ vᵣ := by
  obtain ⟨hρₗ, hρᵣ, hvᵣ, hIa_ineq⟩ := hIa
  have hBρ : 0 < B / ρₗ ^ κ := div_pos hB (Real.rpow_pos_of_pos hρₗ κ)
  filter_upwards [eventually_paramOf_mul_lt_one hB hΓ₁ hΓ₃ hκ₀ hκ₁ hρₗ,
    eventually_paramOf_mul_lt_one hB hΓ₁ hΓ₃ hκ₀ hκ₁ hρᵣ] with q hqₗ hqᵣ
  exact ⟨hρₗ, hqₗ, hρᵣ, hqᵣ, hvᵣ, by linarith⟩

private lemma tendsto_repulsive_const_zero {B Γ κ x : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    Tendsto (fun q : ℝ × ℝ ↦
      let P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
      P.A * (x / (1 - P.a * x)) ^ P.Γ) vanishingFilter (𝓝 0) := by
  have h1 : Tendsto (fun q : ℝ × ℝ ↦ q.2 * (x / (1 - q.1 * x)) ^ Γ) vanishingFilter (𝓝 0) := by
    have hq1 : Tendsto (fun q : ℝ × ℝ ↦ q.1) vanishingFilter (𝓝 0) :=
      tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    have hq2 : Tendsto (fun q : ℝ × ℝ ↦ q.2) vanishingFilter (𝓝 0) :=
      tendsto_snd.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    have hden : Tendsto (fun q : ℝ × ℝ ↦ 1 - q.1 * x) vanishingFilter (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hq1.mul_const x)
    have hquot : Tendsto (fun q : ℝ × ℝ ↦ x / (1 - q.1 * x)) vanishingFilter (𝓝 x) := by
      have hdiv := tendsto_const_nhds (x := x) |>.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr fun q ↦ by simp
    have hpow : Tendsto (fun q : ℝ × ℝ ↦ (x / (1 - q.1 * x)) ^ Γ) vanishingFilter (𝓝 (x ^ Γ)) :=
      hquot.rpow_const (Or.inr (by linarith))
    simpa using hq2.mul hpow
  refine h1.congr' ?_
  filter_upwards [eventually_paramOf_pos hB hΓ₁ hΓ₃ hκ₀ hκ₁] with q ⟨_, _, hpa, hpA⟩
  dsimp only
  rw [hpa, hpA]
  rfl

private lemma tendsto_rarefactionVel_const_limit {B Γ κ ρₗ vₗ M : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    Tendsto (fun q : ℝ × ℝ ↦
      rarefactionVel (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ M)
      vanishingFilter (𝓝 (vₗ - B / ρₗ ^ κ + B / M ^ κ)) := by
  have hL := tendsto_repulsive_const_zero (x := ρₗ) hB hΓ₁ hΓ₃ hκ₀ hκ₁
  have hM' := tendsto_repulsive_const_zero (x := M) hB hΓ₁ hΓ₃ hκ₀ hκ₁
  have hsum := ((tendsto_const_nhds (x := vₗ)).add hL).sub
    (tendsto_const_nhds (x := B / ρₗ ^ κ)) |>.sub (hM'.sub (tendsto_const_nhds (x := B / M ^ κ)))
  have heq : vₗ + 0 - B / ρₗ ^ κ - (0 - B / M ^ κ) = vₗ - B / ρₗ ^ κ + B / M ^ κ := by ring
  rw [heq] at hsum
  refine hsum.congr fun q ↦ ?_
  simp only [rarefactionVel_def, chaplyginPressure_def, paramOf]
  ring

end VanishingFamily

/-! ### 2. Lemmas `\ref{l1}`, `\ref{l6}`, `\ref{l2}`, `\ref{l3}` in Region $I(a)$ -/

section DeltaShockLemmas

/-- **Lemma 3.1 (`\ref{l1}`)**: in Region $I(a)$ ($\upsilon_r \le \upsilon_l - B/\varrho_l^\kappa$),
the intermediate density $\varrho_*$ diverges to $+\infty$ as $(a, A) \to (0^+, 0^+)$. -/
theorem tendsto_intermediateDensity_atTop {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ) :
    Tendsto (fun q : ℝ × ℝ ↦
      intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ)
      vanishingFilter atTop := by
  obtain ⟨hρₗ, hρᵣ, hvᵣ, hIa_ineq⟩ := hIa
  rw [tendsto_atTop]
  intro M₀
  set M : ℝ := max (max M₀ (ρₗ + 1)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_gt_ρₗ : ρₗ < M :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  have hM_ge_M₀ : M₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hBM : 0 < B / M ^ κ := div_pos hB (Real.rpow_pos_of_pos hM_pos κ)
  have hlim_curve := tendsto_rarefactionVel_const_limit (ρₗ := ρₗ) (vₗ := vₗ) (M := M)
    hB hΓ₁ hΓ₃ hκ₀ hκ₁
  have h_ev_curve : ∀ᶠ q : ℝ × ℝ in vanishingFilter,
      vᵣ < rarefactionVel (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ M :=
    hlim_curve.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [eventually_inRegionI_of_regionIa hB hΓ₁ hΓ₃ hκ₀ hκ₁ ⟨hρₗ, hρᵣ, hvᵣ, hIa_ineq⟩,
    eventually_paramOf_mul_lt_one hB hΓ₁ hΓ₃ hκ₀ hκ₁ hM_pos, h_ev_curve] with q hqI hqM hcurveM
  set P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
  obtain ⟨hρs_gt, hρs_lt, hρs_eq⟩ := intermediateDensity_regionI_spec hqI
  set ρs := intermediateDensity P ρₗ vₗ vᵣ
  have hM_mem : M ∈ Ioo 0 (1 / P.a) := ⟨hM_pos, (P.lt_inv_a_iff).mpr hqM⟩
  have hρs_mem : ρs ∈ Ioo 0 (1 / P.a) := ⟨hρₗ.trans hρs_gt, (P.lt_inv_a_iff).mpr hρs_lt⟩
  have hval_ρs : rarefactionVel P ρₗ vₗ ρs = vᵣ := by
    rw [rarefactionVel_def]
    linarith
  have hM_lt_ρs : M < ρs := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h_eq | hlt
    · rw [h_eq] at hval_ρs
      linarith
    · have hanti := strictAntiOn_rarefactionVel P ρₗ vₗ hρs_mem hM_mem hlt
      linarith
  exact hM_ge_M₀.trans hM_lt_ρs.le

/-- **Lemma 3.2 (`\ref{l6}`)**: in Region $I(a)$, the repulsive pressure term satisfies
$\lim_{a, A \to 0^+} A\left(\frac{\varrho_*}{1 - a\varrho_*}\right)^\Gamma =
\upsilon_l - \upsilon_r - \frac{B}{\varrho_l^\kappa}$. -/
theorem tendsto_repulsivePressure_of_regionIa {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ) :
    Tendsto (fun q : ℝ × ℝ ↦
      let P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
      let ρs := intermediateDensity P ρₗ vₗ vᵣ
      P.A * (ρs / (1 - P.a * ρs)) ^ P.Γ)
      vanishingFilter (𝓝 (vₗ - vᵣ - B / ρₗ ^ κ)) := by
  have hρs_top := tendsto_intermediateDensity_atTop (Γ := Γ) hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa
  have hρs_rpow : Tendsto (fun q : ℝ × ℝ ↦
      (intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ) ^ κ)
      vanishingFilter atTop :=
    (tendsto_rpow_atTop hκ₀).comp hρs_top
  have hB_rpow : Tendsto (fun q : ℝ × ℝ ↦
      B / (intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ) ^ κ)
      vanishingFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop hρs_rpow
  have hL := tendsto_repulsive_const_zero (x := ρₗ) hB hΓ₁ hΓ₃ hκ₀ hκ₁
  have hsum := ((tendsto_const_nhds (x := vₗ - vᵣ - B / ρₗ ^ κ)).add hL).add hB_rpow
  have heq : (vₗ - vᵣ - B / ρₗ ^ κ) + 0 + 0 = vₗ - vᵣ - B / ρₗ ^ κ := by ring
  rw [heq] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_inRegionI_of_regionIa hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa] with q hqI
  obtain ⟨_, _, hcurve⟩ := intermediateDensity_regionI_spec hqI
  simp only [chaplyginPressure_def, paramOf] at hcurve ⊢
  linarith

/-- **Lemma 3.3 (`\ref{l2}`)**: in Region $I(a)$, both the 1-shock speed $\sigma_1$ and contact
discontinuity speed $\sigma_2 = \upsilon_r$ converge to $\upsilon_r$ as $(a, A) \to (0^+, 0^+)$. -/
theorem tendsto_shockSpeed_and_contactSpeed {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ) :
    Tendsto (fun q : ℝ × ℝ ↦
      let P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
      shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ))
      vanishingFilter (𝓝 vᵣ) ∧
    Tendsto (fun _ : ℝ × ℝ ↦ vᵣ) vanishingFilter (𝓝 vᵣ) := by
  refine ⟨?_, tendsto_const_nhds⟩
  have hρs_top := tendsto_intermediateDensity_atTop (Γ := Γ) hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa
  have hden : Tendsto (fun q : ℝ × ℝ ↦
      intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ - ρₗ)
      vanishingFilter atTop :=
    tendsto_atTop_add_const_right vanishingFilter (-ρₗ) hρs_top
  have hquot : Tendsto (fun q : ℝ × ℝ ↦
      ρₗ * (vₗ - vᵣ) / (intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ - ρₗ))
      vanishingFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub := (tendsto_const_nhds (x := vᵣ)).sub hquot
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_inRegionI_of_regionIa hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa] with q hqI
  obtain ⟨hρs_gt, _, hcurve⟩ := intermediateDensity_regionI_spec hqI
  dsimp only
  set P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
  set ρs := intermediateDensity P ρₗ vₗ vᵣ
  rw [shockSpeedOne_eq_right P hρs_gt.ne' hcurve]
  have hp_diff : chaplyginPressure P ρs - chaplyginPressure P ρₗ = vₗ - vᵣ := by linarith
  rw [hp_diff]

private lemma sjDensity_ae_eq_intermediate {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ) :
    ∀ᵐ ζ ∂volume,
      ζ ∈ Ioc (shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)) vᵣ →
        sjDensity P ρₗ vₗ ρᵣ vᵣ ζ = intermediateDensity P ρₗ vₗ vᵣ := by
  have _ := hI
  have hne : ∀ᵐ ζ ∂volume, ζ ≠ vᵣ := by
    rw [ae_iff]
    simp
  exact hne.mono fun ζ hne hζ ↦ by
    have h1 : ¬(ζ < shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)) :=
      not_lt.mpr hζ.1.le
    have h2 : ζ < vᵣ := lt_of_le_of_ne hζ.2 hne
    simp only [sjDensity_def, h1, h2, ↓reduceIte]

private lemma setIntegral_sjDensity_layer {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ) :
    let ρs := intermediateDensity P ρₗ vₗ vᵣ
    let σ₁ := shockSpeedOne P ρₗ vₗ ρs
    ∫ ζ in Ioc σ₁ vᵣ, sjDensity P ρₗ vₗ ρᵣ vᵣ ζ = ρs * (vᵣ - σ₁) := by
  dsimp only
  set ρs := intermediateDensity P ρₗ vₗ vᵣ
  set σ₁ := shockSpeedOne P ρₗ vₗ ρs
  have hσ_lt : σ₁ < vᵣ := sj_wave_speed_lt hI
  rw [setIntegral_congr_ae measurableSet_Ioc (sjDensity_ae_eq_intermediate hI),
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hσ_lt.le), mul_comm]

/-- **Lemma 3.4 (`\ref{l3}`, `\eqref{p17}`)**: in Region $I(a)$, the intermediate-layer mass
$\int_{\sigma_1}^{\sigma_2} \varrho_*\,d\zeta$ converges to
$\varrho_l(\upsilon_l - \upsilon_r) \neq 0$ as $(a, A) \to (0^+, 0^+)$. -/
theorem tendsto_shockLayerMass {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ) :
    Tendsto (fun q : ℝ × ℝ ↦
      let P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
      let σ₁ := shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)
      ∫ ζ in Ioc σ₁ vᵣ, sjDensity P ρₗ vₗ ρᵣ vᵣ ζ)
      vanishingFilter (𝓝 (ρₗ * (vₗ - vᵣ))) ∧
    ρₗ * (vₗ - vᵣ) ≠ 0 := by
  obtain ⟨hρₗ, hρᵣ, hvᵣ, hIa_ineq⟩ := hIa
  have hBρ : 0 < B / ρₗ ^ κ := div_pos hB (Real.rpow_pos_of_pos hρₗ κ)
  have hv_diff : 0 < vₗ - vᵣ := by linarith
  refine ⟨?_, mul_ne_zero hρₗ.ne' hv_diff.ne'⟩
  have hσ₁ :=
    (tendsto_shockSpeed_and_contactSpeed (Γ := Γ) hB hΓ₁ hΓ₃ hκ₀ hκ₁ ⟨hρₗ, hρᵣ, hvᵣ, hIa_ineq⟩).1
  have hlim : Tendsto (fun q : ℝ × ℝ ↦
      ρₗ * (vₗ - shockSpeedOne (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ
        (intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ)))
      vanishingFilter (𝓝 (ρₗ * (vₗ - vᵣ))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds (x := vₗ)).sub hσ₁)
  refine hlim.congr' ?_
  filter_upwards [eventually_inRegionI_of_regionIa hB hΓ₁ hΓ₃ hκ₀ hκ₁ ⟨hρₗ, hρᵣ, hvᵣ, hIa_ineq⟩]
    with q hqI
  dsimp only
  rw [setIntegral_sjDensity_layer hqI]
  have hrh := (isShockWave_satisfiesRH (isShockWave_intermediate_regionI hqI)).1
  linarith

end DeltaShockLemmas

/-! ### 3. Theorem 3.5: Convergence of $S + J$ to a Delta Shock (`\eqref{p20}`–`\eqref{p27}`) -/

section DeltaShockTheorem

/-- **Theorem 3.5(i) (`\eqref{p20}`)**: in Region $I(a)$, the $S + J$ velocity profile
$\upsilon_{a, A}(x/t)$ converges pointwise for every $(x, t)$ with $t > 0$ to $\upsilon_l$ for
$x < \upsilon_r t$ and $\upsilon_r$ for $x \ge \upsilon_r t$ as $(a, A) \to (0^+, 0^+)$. -/
theorem deltaShock_velocity_pointwise_limit {B Γ κ ρₗ vₗ ρᵣ vᵣ x t : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ) (ht : 0 < t) :
    (x < vᵣ * t → Tendsto (fun q : ℝ × ℝ ↦
      sjVelocity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ (x / t))
      vanishingFilter (𝓝 vₗ)) ∧
    (vᵣ * t ≤ x → Tendsto (fun q : ℝ × ℝ ↦
      sjVelocity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ (x / t))
      vanishingFilter (𝓝 vᵣ)) := by
  have hσ₁ := (tendsto_shockSpeed_and_contactSpeed (Γ := Γ) hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa).1
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hdiv : x / t < vᵣ := (div_lt_iff₀ ht).mpr hx
    have hev : ∀ᶠ q : ℝ × ℝ in vanishingFilter,
        sjVelocity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ (x / t) = vₗ := by
      filter_upwards [hσ₁.eventually (Ioi_mem_nhds hdiv)] with q hq
      simp only [sjVelocity_def, hq, ↓reduceIte]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hdiv : vᵣ ≤ x / t := (le_div_iff₀ ht).mpr hx
    have hev : ∀ᶠ q : ℝ × ℝ in vanishingFilter,
        sjVelocity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ (x / t) = vᵣ := by
      filter_upwards [eventually_inRegionI_of_regionIa hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa] with q hqI
      have hlt := sj_wave_speed_lt hqI
      have hnot : ¬(x / t < shockSpeedOne (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ
          (intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ)) :=
        not_lt.mpr (by linarith)
      simp only [sjVelocity_def, hnot, ↓reduceIte]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma abs_intermediate_flux_le {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ M : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ)
    (hσ_lo : vᵣ - 1 < shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ))
    {φ' : ℝ → ℝ} (hφ'_cont : Continuous φ')
    (hφ'_bdd : ∀ ζ ∈ Icc (vᵣ - 1) (vᵣ + 1), |φ' ζ| ≤ M) :
    let σ₁ := shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)
    |∫ ζ in σ₁..vᵣ, sjDensity P ρₗ vₗ ρᵣ vᵣ ζ * (sjVelocity P ρₗ vₗ vᵣ ζ - ζ) * φ' ζ| ≤
      (∫ ζ in Ioc σ₁ vᵣ, sjDensity P ρₗ vₗ ρᵣ vᵣ ζ) * (vᵣ - σ₁) * M := by
  dsimp only
  set ρs := intermediateDensity P ρₗ vₗ vᵣ
  set σ₁ := shockSpeedOne P ρₗ vₗ ρs
  have hσ_lt : σ₁ < vᵣ := sj_wave_speed_lt hI
  have hρs_pos : 0 < ρs := hI.1.trans (intermediateDensity_regionI_spec hI).1
  have hu : (uIoo σ₁ vᵣ).EqOn
      (fun ζ ↦ sjDensity P ρₗ vₗ ρᵣ vᵣ ζ * (sjVelocity P ρₗ vₗ vᵣ ζ - ζ) * φ' ζ)
      (fun ζ ↦ ρs * (vᵣ - ζ) * φ' ζ) := by
    intro ζ hζ
    rw [uIoo_of_le hσ_lt.le] at hζ
    have h1 : ¬(ζ < σ₁) := not_lt.mpr hζ.1.le
    simp only [sjDensity_def, sjVelocity_def, ρs, σ₁, h1, hζ.2, ↓reduceIte]
  rw [intervalIntegral.integral_congr_uIoo hu, setIntegral_sjDensity_layer hI]
  calc
    |∫ ζ in σ₁..vᵣ, ρs * (vᵣ - ζ) * φ' ζ|
        ≤ ∫ ζ in σ₁..vᵣ, |ρs * (vᵣ - ζ) * φ' ζ| :=
          intervalIntegral.abs_integral_le_integral_abs hσ_lt.le
    _ ≤ ∫ _ in σ₁..vᵣ, ρs * (vᵣ - σ₁) * M := by
          refine intervalIntegral.integral_mono_on hσ_lt.le
            (((continuous_const.mul (continuous_const.sub continuous_id)).mul
              hφ'_cont).abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun ζ hζ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos hρs_pos, abs_of_nonneg (by linarith [hζ.2])]
          have hφ'_le : |φ' ζ| ≤ M :=
            hφ'_bdd ζ ⟨by linarith [hζ.1, hσ_lo], by linarith [hζ.2]⟩
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hζ.1]) hρs_pos.le)
            hφ'_le (abs_nonneg _) (mul_nonneg hρs_pos.le (by linarith))
    _ = ρs * (vᵣ - σ₁) * (vᵣ - σ₁) * M := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring

/-- **Theorem 3.5(ii) (`\eqref{p25}`)**: in Region $I(a)$, the intermediate flux integral
$\int_{\sigma_1}^{\sigma_2} \varrho_{a,A}(\upsilon_{a,A} - \zeta)\,\phi'(\zeta)\,d\zeta$
vanishes as $(a, A) \to (0^+, 0^+)$ for every $C^1$ function $\phi$. -/
theorem deltaShock_intermediate_flux_tendsto_zero {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ)
    {φ' : ℝ → ℝ} (hφ'_cont : Continuous φ') :
    Tendsto (fun q : ℝ × ℝ ↦
      let P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
      let σ₁ := shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)
      ∫ ζ in σ₁..vᵣ, sjDensity P ρₗ vₗ ρᵣ vᵣ ζ * (sjVelocity P ρₗ vₗ vᵣ ζ - ζ) * φ' ζ)
      vanishingFilter (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ'_cont.continuousOn (s := Icc (vᵣ - 1) (vᵣ + 1)))
  set M : ℝ := max M₀ 0
  have hφ'_bdd : ∀ ζ ∈ Icc (vᵣ - 1) (vᵣ + 1), |φ' ζ| ≤ M := fun ζ hζ ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₀ ζ hζ) (le_max_left _ _)
  have hσ₁ := (tendsto_shockSpeed_and_contactSpeed (Γ := Γ) hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa).1
  have hmass := (tendsto_shockLayerMass (Γ := Γ) hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa).1
  have hub_lim : Tendsto (fun q : ℝ × ℝ ↦
      let P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
      let σ₁ := shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)
      (∫ ζ in Ioc σ₁ vᵣ, sjDensity P ρₗ vₗ ρᵣ vᵣ ζ) * (vᵣ - σ₁) * M)
      vanishingFilter (𝓝 (ρₗ * (vₗ - vᵣ) * (vᵣ - vᵣ) * M)) :=
    (hmass.mul ((tendsto_const_nhds (x := vᵣ)).sub hσ₁)).mul_const M
  rw [sub_self, mul_zero, zero_mul] at hub_lim
  have hev_bound : ∀ᶠ q : ℝ × ℝ in vanishingFilter,
      let P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
      let σ₁ := shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)
      |∫ ζ in σ₁..vᵣ, sjDensity P ρₗ vₗ ρᵣ vᵣ ζ * (sjVelocity P ρₗ vₗ vᵣ ζ - ζ) * φ' ζ| ≤
        (∫ ζ in Ioc σ₁ vᵣ, sjDensity P ρₗ vₗ ρᵣ vᵣ ζ) * (vᵣ - σ₁) * M := by
    filter_upwards [eventually_inRegionI_of_regionIa hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa,
      hσ₁.eventually (Ioi_mem_nhds (by linarith : vᵣ - 1 < vᵣ))] with q hqI hσ_lo
    exact abs_intermediate_flux_le hqI hσ_lo hφ'_cont hφ'_bdd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hub_lim.neg) hub_lim
    (hev_bound.mono fun _ h ↦ (abs_le.mp h).1)
    (hev_bound.mono fun _ h ↦ (abs_le.mp h).2)

private lemma sj_delta_hypotheses {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ) :
    let P := fun q : ℝ × ℝ ↦ paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
    let α := fun q : ℝ × ℝ ↦ shockSpeedOne (P q) ρₗ vₗ (intermediateDensity (P q) ρₗ vₗ vᵣ)
    (∀ᶠ q in vanishingFilter, α q ≤ vᵣ) ∧
    Tendsto α vanishingFilter (𝓝 vᵣ) ∧
    (∀ᶠ q in vanishingFilter, ∀ ζ < α q, sjDensity (P q) ρₗ vₗ ρᵣ vᵣ ζ = ρₗ) ∧
    (∀ᶠ q in vanishingFilter, ∀ ζ > vᵣ, sjDensity (P q) ρₗ vₗ ρᵣ vᵣ ζ = ρᵣ) ∧
    (∀ᶠ q in vanishingFilter, IntegrableOn (sjDensity (P q) ρₗ vₗ ρᵣ vᵣ) (Ioc (α q) vᵣ)) ∧
    (∃ C : ℝ, ∀ᶠ q in vanishingFilter,
      ∫ ζ in Ioc (α q) vᵣ, |sjDensity (P q) ρₗ vₗ ρᵣ vᵣ ζ| ≤ C) ∧
    Tendsto (fun q ↦ ∫ ζ in Ioc (α q) vᵣ, sjDensity (P q) ρₗ vₗ ρᵣ vᵣ ζ)
      vanishingFilter (𝓝 (ρₗ * (vₗ - vᵣ))) := by
  have hI := eventually_inRegionI_of_regionIa hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa
  have hσ₁ := (tendsto_shockSpeed_and_contactSpeed (Γ := Γ) hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa).1
  have hmass := (tendsto_shockLayerMass (Γ := Γ) hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa).1
  refine ⟨?_, hσ₁, ?_, ?_, ?_, ?_, hmass⟩
  · filter_upwards [hI] with q hqI
    exact (sj_wave_speed_lt hqI).le
  · filter_upwards [hI] with q hqI
    intro ζ hζ
    exact (sj_boundary_values hqI).1 ζ hζ |>.1
  · filter_upwards [hI] with q hqI
    intro ζ hζ
    exact (sj_boundary_values hqI).2 ζ hζ |>.1
  · filter_upwards [hI] with q hqI
    have hae := (ae_restrict_iff' measurableSet_Ioc).mpr
      ((sjDensity_ae_eq_intermediate hqI).mono fun _ h hζ ↦ (h hζ).symm)
    exact (integrableOn_const (by simp [Real.volume_Ioc])).congr_fun_ae hae
  · obtain ⟨hρₗ, _, _, hIa_ineq⟩ := hIa
    have hBρ : 0 < B / ρₗ ^ κ := div_pos hB (Real.rpow_pos_of_pos hρₗ κ)
    have hlt1 : ρₗ * (vₗ - vᵣ) < ρₗ * (vₗ - vᵣ) + 1 := by linarith
    refine ⟨ρₗ * (vₗ - vᵣ) + 1, ?_⟩
    filter_upwards [hI, hmass.eventually (Iio_mem_nhds hlt1)] with q hqI hq_mass
    set P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
    set ρs := intermediateDensity P ρₗ vₗ vᵣ
    set σ₁ := shockSpeedOne P ρₗ vₗ ρs
    have hρs_pos : 0 < ρs := hρₗ.trans (intermediateDensity_regionI_spec hqI).1
    have hae : ∀ᵐ ζ ∂volume, ζ ∈ Ioc σ₁ vᵣ →
        |sjDensity P ρₗ vₗ ρᵣ vᵣ ζ| = sjDensity P ρₗ vₗ ρᵣ vᵣ ζ :=
      (sjDensity_ae_eq_intermediate hqI).mono fun ζ h hζ ↦ by
        rw [h hζ, abs_of_pos hρs_pos]
    rw [setIntegral_congr_ae measurableSet_Ioc hae]
    exact hq_mass.le

/-- **Theorem 3.5(ii) (`\eqref{p26}`)**: in Region $I(a)$, the self-similar density
$\varrho_{a, A}(\zeta)$ converges weakly in $\mathcal{D}'(\mathbb{R})$ as $(a, A) \to (0^+, 0^+)$
to $H(\zeta - \upsilon_r) + \varrho_l(\upsilon_l - \upsilon_r)\delta_{\upsilon_r}$. -/
theorem deltaShock_weak_1d_limit {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun q : ℝ × ℝ ↦
      ∫ ζ : ℝ, sjDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ ρᵣ vᵣ ζ * ψ ζ)
      vanishingFilter
      (𝓝 ((∫ ζ : ℝ, ConservationLaw.heavisideStep ρₗ ρᵣ (ζ - vᵣ) * ψ ζ) +
        ρₗ * (vₗ - vᵣ) * ψ vᵣ)) := by
  obtain ⟨hαβ, hα, hleft, hright, hint, hl1, hmass⟩ :=
    sj_delta_hypotheses hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa
  exact ConservationLaw.tendsto_integral_selfSimilar_delta
    hαβ hα tendsto_const_nhds hleft hright hint hl1 hmass hψ_cont hψ_supp

/-- **Theorem 3.5(iii) (`\eqref{p27}`)**: in Region $I(a)$, the spacetime density
$\varrho_{a, A}(x/t)$ converges distributionally on $\mathbb{R} \times (0, \infty)$ as
$(a, A) \to (0^+, 0^+)$ to $H(x - \upsilon_r t) + w(t)\delta_{x = \upsilon_r t}$ with Dirac
weight $w(t) = \varrho_l(\upsilon_l - \upsilon_r)t$. -/
theorem deltaShock_spacetime_limit {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ)
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun q : ℝ × ℝ ↦
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
        sjDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ ρᵣ vᵣ (x / t) * φ (x, t))
      vanishingFilter
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          ConservationLaw.heavisideStep ρₗ ρᵣ (x - vᵣ * t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), ρₗ * (vₗ - vᵣ) * t * φ (vᵣ * t, t))) := by
  have : vanishingFilter.IsCountablyGenerated := by
    unfold vanishingFilter
    infer_instance
  obtain ⟨hαβ, hα, hleft, hright, hint, hl1, hmass⟩ :=
    sj_delta_hypotheses hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa
  exact ConservationLaw.tendsto_spacetime_selfSimilar_delta
    hαβ hα tendsto_const_nhds hleft hright hint hl1 hmass hφ_cont hφ_supp

/-- **Theorem 3.5(iii) (`\eqref{p27}` on `TestFunction Ω ℝ n`)**: specialization of
`deltaShock_spacetime_limit` to Mathlib bundled test functions `TestFunction Ω ℝ n`. -/
theorem deltaShock_spacetime_testFunction_limit {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIa : InRegionIa B κ ρₗ vₗ ρᵣ vᵣ)
    {Ω : TopologicalSpace.Opens (ℝ × ℝ)} {n : ℕ∞} (φ : TestFunction Ω ℝ n) :
    Tendsto (fun q : ℝ × ℝ ↦
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
        sjDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ ρᵣ vᵣ (x / t) * φ (x, t))
      vanishingFilter
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          ConservationLaw.heavisideStep ρₗ ρᵣ (x - vᵣ * t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), ρₗ * (vₗ - vᵣ) * t * φ (vᵣ * t, t))) := by
  have : vanishingFilter.IsCountablyGenerated := by
    unfold vanishingFilter
    infer_instance
  obtain ⟨hαβ, hα, hleft, hright, hint, hl1, hmass⟩ :=
    sj_delta_hypotheses hB hΓ₁ hΓ₃ hκ₀ hκ₁ hIa
  exact ConservationLaw.tendsto_spacetime_selfSimilar_delta_testFunction
    hαβ hα tendsto_const_nhds hleft hright hint hl1 hmass φ

end DeltaShockTheorem

/-! ### 4. Finite Density Bound in Region $I(b)$ (`\eqref{p30}`) and Non-Vacuum in Region $II$
(`\eqref{p33}`) -/

section RegionIbAndRegionII

/-- **Section 3.1 Case (ii) (`\eqref{p28}`–`\eqref{p30}`)**: in Region $I(b)$
($\upsilon_l - B/\varrho_l^\kappa < \upsilon_r < \upsilon_l$), the intermediate density $\varrho_*$
stays uniformly bounded above as $(a, A) \to (0^+, 0^+)$ and hence does not form a delta shock. -/
theorem intermediateDensity_bounded_of_regionIb {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hIb : InRegionIb B κ ρₗ vₗ ρᵣ vᵣ) :
    ∃ M : ℝ, ρₗ < M ∧ ∀ᶠ q : ℝ × ℝ in vanishingFilter,
      intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ ≤ M := by
  obtain ⟨hρₗ, hρᵣ, hvᵣ, hIb_lo, hIb_hi⟩ := hIb
  have hgap : 0 < vᵣ - (vₗ - B / ρₗ ^ κ) := by linarith
  have hlim_zero : Tendsto (fun m : ℝ ↦ B / m ^ κ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hκ₀)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hlim_zero.eventually (Iio_mem_nhds hgap))
  set M : ℝ := max (max M₀ (ρₗ + 1)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_gt_ρₗ : ρₗ < M :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  have hBM_lt : B / M ^ κ < vᵣ - (vₗ - B / ρₗ ^ κ) :=
    hM₀ M ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨M, hM_gt_ρₗ, ?_⟩
  have hlim_curve := tendsto_rarefactionVel_const_limit (ρₗ := ρₗ) (vₗ := vₗ) (M := M)
    hB hΓ₁ hΓ₃ hκ₀ hκ₁
  have h_ev_curve : ∀ᶠ q : ℝ × ℝ in vanishingFilter,
      rarefactionVel (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ M < vᵣ :=
    hlim_curve.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [eventually_paramOf_mul_lt_one hB hΓ₁ hΓ₃ hκ₀ hκ₁ hρₗ,
    eventually_paramOf_mul_lt_one hB hΓ₁ hΓ₃ hκ₀ hκ₁ hρᵣ,
    eventually_paramOf_mul_lt_one hB hΓ₁ hΓ₃ hκ₀ hκ₁ hM_pos,
    h_ev_curve] with q hqₗ hqᵣ hqM hcurveM
  set P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
  have hqI : InRegionI P ρₗ vₗ ρᵣ vᵣ := ⟨hρₗ, hqₗ, hρᵣ, hqᵣ, hvᵣ, hIb_hi⟩
  obtain ⟨hρs_gt, hρs_lt, hρs_eq⟩ := intermediateDensity_regionI_spec hqI
  set ρs := intermediateDensity P ρₗ vₗ vᵣ
  have hM_mem : M ∈ Ioo 0 (1 / P.a) := ⟨hM_pos, (P.lt_inv_a_iff).mpr hqM⟩
  have hρs_mem : ρs ∈ Ioo 0 (1 / P.a) := ⟨hρₗ.trans hρs_gt, (P.lt_inv_a_iff).mpr hρs_lt⟩
  have hval_ρs : rarefactionVel P ρₗ vₗ ρs = vᵣ := by
    rw [rarefactionVel_def]
    linarith
  by_contra hgt
  push Not at hgt
  have hanti := strictAntiOn_rarefactionVel P ρₗ vₗ hM_mem hρs_mem hgt
  linarith

/-- **Section 3.2 (`\eqref{p31}`–`\eqref{p33}`)**: in Region $II$ ($\upsilon_l \le \upsilon_r$),
the intermediate density $\varrho_*$ satisfies the uniform positive lower bound
$\varrho_* \ge (B / (\upsilon_r - \upsilon_l + B/\varrho_l^\kappa))^{1/\kappa} > 0$ for all
admissible $(a, A)$. -/
theorem intermediateDensity_pos_lowerBound_regionII {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hII : InRegionII P ρₗ vₗ ρᵣ vᵣ) :
    0 < (P.B / (vᵣ - vₗ + P.B / ρₗ ^ P.κ)) ^ (1 / P.κ) ∧
    (P.B / (vᵣ - vₗ + P.B / ρₗ ^ P.κ)) ^ (1 / P.κ) ≤ intermediateDensity P ρₗ vₗ vᵣ := by
  obtain ⟨hρₗ, hρₗ_lt, hρᵣ, hρᵣ_lt, hv_ge⟩ := hII
  obtain ⟨hρs_pos, hρs_le, hcurve⟩ :=
    intermediateDensity_regionII_spec ⟨hρₗ, hρₗ_lt, hρᵣ, hρᵣ_lt, hv_ge⟩
  set ρs := intermediateDensity P ρₗ vₗ vᵣ
  have hC_pos : 0 < vᵣ - vₗ + P.B / ρₗ ^ P.κ := by
    have : 0 < P.B / ρₗ ^ P.κ := div_pos P.hB (Real.rpow_pos_of_pos hρₗ P.κ)
    linarith
  have hlow_pos : 0 < (P.B / (vᵣ - vₗ + P.B / ρₗ ^ P.κ)) ^ (1 / P.κ) :=
    Real.rpow_pos_of_pos (div_pos P.hB hC_pos) _
  refine ⟨hlow_pos, ?_⟩
  have hrep_le : P.A * (ρs / (1 - P.a * ρs)) ^ P.Γ ≤ P.A * (ρₗ / (1 - P.a * ρₗ)) ^ P.Γ := by
    refine mul_le_mul_of_nonneg_left ?_ P.hA.le
    refine Real.rpow_le_rpow (div_nonneg hρs_pos.le (by nlinarith [P.ha, hρₗ_lt])) ?_ P.hΓ_pos.le
    have hden_s : 0 < 1 - P.a * ρs := by nlinarith [P.ha, hρₗ_lt]
    have hden_l : 0 < 1 - P.a * ρₗ := P.one_sub_mul_pos hρₗ_lt
    rw [div_le_div_iff₀ hden_s hden_l]
    nlinarith
  have hB_le : P.B / ρs ^ P.κ ≤ vᵣ - vₗ + P.B / ρₗ ^ P.κ := by
    simp only [chaplyginPressure_def] at hcurve
    linarith
  have hpow_ge : P.B / (vᵣ - vₗ + P.B / ρₗ ^ P.κ) ≤ ρs ^ P.κ := by
    rw [div_le_iff₀ hC_pos]
    have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hρs_pos P.κ)).mp hB_le
    linarith
  calc
    (P.B / (vᵣ - vₗ + P.B / ρₗ ^ P.κ)) ^ (1 / P.κ)
        ≤ (ρs ^ P.κ) ^ (1 / P.κ) :=
          Real.rpow_le_rpow (div_nonneg P.hB.le hC_pos.le) hpow_ge (one_div_nonneg.mpr P.hκ_pos.le)
    _ = ρs := by
          rw [one_div]
          exact Real.rpow_rpow_inv hρs_pos.le P.hκ_pos.ne'

/-- **No-vacuum theorem in Region $II$ (`\eqref{p33}`)**: as $(a, A) \to (0^+, 0^+)$, the
intermediate density $\varrho_*$ does not converge to $0$. -/
theorem not_tendsto_intermediateDensity_zero_regionII {B Γ κ ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hB : 0 < B) (hΓ₁ : 1 ≤ Γ) (hΓ₃ : Γ ≤ 3) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hv_ge : vₗ ≤ vᵣ) :
    ¬Tendsto (fun q : ℝ × ℝ ↦
      intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ)
      vanishingFilter (𝓝 0) := by
  intro hzero
  set c : ℝ := (B / (vᵣ - vₗ + B / ρₗ ^ κ)) ^ (1 / κ)
  have hc_pos : 0 < c := by
    have hC : 0 < vᵣ - vₗ + B / ρₗ ^ κ := by
      have : 0 < B / ρₗ ^ κ := div_pos hB (Real.rpow_pos_of_pos hρₗ κ)
      linarith
    exact Real.rpow_pos_of_pos (div_pos hB hC) _
  have hev_lt : ∀ᶠ q : ℝ × ℝ in vanishingFilter,
      intermediateDensity (paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q) ρₗ vₗ vᵣ < c :=
    hzero.eventually (Iio_mem_nhds hc_pos)
  have hnonempty : (vanishingFilter : Filter (ℝ × ℝ)).NeBot :=
    Filter.prod_neBot.mpr ⟨nhdsGT_neBot 0, nhdsGT_neBot 0⟩
  obtain ⟨q, hqₗ, hqᵣ, hq_lt⟩ := (eventually_paramOf_mul_lt_one hB hΓ₁ hΓ₃ hκ₀ hκ₁ hρₗ |>.and
    (eventually_paramOf_mul_lt_one hB hΓ₁ hΓ₃ hκ₀ hκ₁ hρᵣ |>.and hev_lt)).exists
  set P := paramOf B Γ κ hB hΓ₁ hΓ₃ hκ₀ hκ₁ q
  have hqII : InRegionII P ρₗ vₗ ρᵣ vᵣ := ⟨hρₗ, hqₗ, hρᵣ, hqᵣ, hv_ge⟩
  have hlb := (intermediateDensity_pos_lowerBound_regionII hqII).2
  dsimp only [P, paramOf, c] at hlb hq_lt
  linarith

end RegionIbAndRegionII

end Papers.arxiv_2406_12318
