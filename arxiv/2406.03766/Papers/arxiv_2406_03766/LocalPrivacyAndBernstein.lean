module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Mohamed Seif, Michal Yemini,
   Andrea J. Goldsmith, H. Vincent Poor, "Privacy Preserving Semi-Decentralized Mean Estimation
   over Intermittently-Connected Networks", arXiv:2406.03766 (v1),
   https://arxiv.org/abs/2406.03766. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03766.SystemModel
public import Papers.arxiv_2406_03766.GaussianMechanismVec
public import PaperLib.Probability.Concentration.Bennett

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Node-to-Node Privacy and Bernstein Concentration Parameter for PriCER

This module formalizes Subsection IV-A, Corollary 4.4, Appendix G-A (Lemma 14.4), and Appendix H
of `arXiv:2406.03766v1` under standard Lean axioms:

1. **Local node-to-node differential privacy (Theorem 4.1)**:
   `localNodeEpsilon`, `localSignalLaw`, probability-space pushforward bridge
   `map_localSignal_eq_localSignalLaw`, and `isApproxIndistinguishable_localSignalLaw` proving
   $(\epsilon_{ij}, p_{ij}\delta_{ij})$-indistinguishability of $\tilde{x}_{ij} =
   \tau_{ij}(\alpha_{ij} x_i + n_{ij})$.
2. **Bernstein concentration parameter (Lemma 14.4 & Corollary 4.4)**: `bernsteinRadius`,
   `bernsteinRadiusPaper`, `bernstein_tail_bound_of_iIndepFun` proved from `Bennett`, and
   `bernsteinRadiusPaper_quad_counterexample` documenting the factor-of-2 omission and the
   missing square on $\max_{k \ne j} \sigma_{kj}^2 / 3$ inside the radical of Equation (8).

## Main declarations

- `Papers.arxiv_2406_03766.localNodeEpsilon`
- `Papers.arxiv_2406_03766.localSignalLaw`
- `Papers.arxiv_2406_03766.map_localSignal_eq_localSignalLaw`
- `Papers.arxiv_2406_03766.isApproxIndistinguishable_localSignalLaw`
- `Papers.arxiv_2406_03766.bernsteinRadius`
- `Papers.arxiv_2406_03766.bernsteinRadiusPaper`
- `Papers.arxiv_2406_03766.bernstein_tail_bound_of_iIndepFun`
- `Papers.arxiv_2406_03766.bernsteinRadiusPaper_quad_counterexample`

## Source correspondence

From `main.tex` (`arXiv:2406.03766v1`):
- Subsection IV-A, Theorem 4.1 (Equations (6)–(7)), Appendix H:
  `localNodeEpsilon`, `localSignalLaw`, `isApproxIndistinguishable_localSignalLaw`.
- Subsection IV-B, Corollary 4.4 (Equation (8)), Appendix G-A (Lemma 14.4):
  `bernsteinRadius`, `bernsteinRadiusPaper`, `bernstein_tail_bound_of_iIndepFun`.

## Formalization notes

Lemma 14.4 omits the factor of $2$ in the denominator $2(V + Mr/3)$ of Bernstein's inequality,
and Equation (8) writes $\max_{k \in [n]\setminus\{j\}} \sigma_{kj}^2 / 9$ instead of
$(\max_{k \in [n]\setminus\{j\}} \sigma_{kj}^2)^2 / 9$ inside the square root of the Bernstein
quadratic root (`bernsteinRadiusPaper_quad_counterexample`).
-/

public section

namespace Papers.arxiv_2406_03766

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators NNReal ENNReal

/-! ### Local node-to-node privacy (`thm:local-privacy-node-node`) -/

/-- Local node-to-node privacy parameter $\epsilon_{ij}$ from Equation (6):
$[2\log(1.25 / \delta_{ij})]^{1/2} \frac{2\alpha_{ij} R}{\sigma_{ij}}$ if $p_{ij} > 0$,
and $0$ if $p_{ij} = 0$. -/
@[expose] noncomputable def localNodeEpsilon (R p_ij α_ij σ_ij δ_ij : ℝ) : ℝ :=
  if 0 < p_ij then
    Real.sqrt (2 * Real.log (1.25 / δ_ij)) * (2 * α_ij * R / σ_ij)
  else 0

theorem localNodeEpsilon_def :
    localNodeEpsilon = fun R p_ij α_ij σ_ij δ_ij ↦
      if 0 < p_ij then
        Real.sqrt (2 * Real.log (1.25 / δ_ij)) * (2 * α_ij * R / σ_ij)
      else 0 :=
  rfl

@[simp]
theorem localNodeEpsilon_apply (R p_ij α_ij σ_ij δ_ij : ℝ) :
    localNodeEpsilon R p_ij α_ij σ_ij δ_ij =
      if 0 < p_ij then
        Real.sqrt (2 * Real.log (1.25 / δ_ij)) * (2 * α_ij * R / σ_ij)
      else 0 :=
  rfl

/-- Nonnegativity of `localNodeEpsilon` when `0 ≤ R`, `0 ≤ α_ij`, and `0 ≤ σ_ij`. -/
theorem localNodeEpsilon_nonneg {R : ℝ} (hR : 0 ≤ R) (p_ij : ℝ) {α_ij σ_ij : ℝ}
    (hα : 0 ≤ α_ij) (hσ : 0 ≤ σ_ij) (δ_ij : ℝ) :
    0 ≤ localNodeEpsilon R p_ij α_ij σ_ij δ_ij := by
  rw [localNodeEpsilon_apply]
  split_ifs with hp
  · exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity) hσ)
  · exact le_rfl

/-- Law of the transmitted node-to-node signal $\tilde{x}_{ij} = \tau_{ij}(\alpha_{ij} x_i +
n_{ij})$ for $\tau_{ij} \sim \mathrm{Ber}(p_{ij})$ independent of
$n_{ij} \sim \mathcal{N}(0, \sigma_{ij}^2 I_d)$. -/
@[expose] noncomputable def localSignalLaw {d : ℕ} (p_ij α_ij σ_ij : ℝ)
    (x_i : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal p_ij • gaussianIso (α_ij • x_i) σ_ij +
    ENNReal.ofReal (1 - p_ij) • Measure.dirac 0

theorem localSignalLaw_def {d : ℕ} :
    (@localSignalLaw d : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin d) →
      Measure (EuclideanSpace ℝ (Fin d))) =
      fun p_ij α_ij σ_ij x_i ↦
        ENNReal.ofReal p_ij • gaussianIso (α_ij • x_i) σ_ij +
          ENNReal.ofReal (1 - p_ij) • Measure.dirac 0 :=
  rfl

@[simp]
theorem localSignalLaw_apply {d : ℕ} (p_ij α_ij σ_ij : ℝ)
    (x_i : EuclideanSpace ℝ (Fin d)) :
    localSignalLaw p_ij α_ij σ_ij x_i =
      ENNReal.ofReal p_ij • gaussianIso (α_ij • x_i) σ_ij +
        ENNReal.ofReal (1 - p_ij) • Measure.dirac 0 :=
  rfl

theorem isProbabilityMeasure_localSignalLaw {d : ℕ} {p_ij : ℝ} (hp0 : 0 ≤ p_ij) (hp1 : p_ij ≤ 1)
    (α_ij σ_ij : ℝ) (x_i : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (localSignalLaw p_ij α_ij σ_ij x_i) :=
  isProbabilityMeasure_bernoulliMix (Measure.dirac 0) (gaussianIso (α_ij • x_i) σ_ij) hp0 hp1

/-- On any probability space `(Ω, μ)`, if $\tau_{ij} \sim \mathrm{Ber}(p_{ij})$ and
$n_{ij} \sim \mathcal{N}(0, \sigma_{ij}^2 I_d)$ are independent, then the pushforward law of
$\tau_{ij}(\alpha_{ij} x_i + n_{ij})$ equals `localSignalLaw p_ij α_ij σ_ij x_i`. -/
theorem map_localSignal_eq_localSignalLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} {τ : Ω → ℝ}
    {noise : Ω → EuclideanSpace ℝ (Fin d)} (hτ : Measurable τ) (hnoise : Measurable noise)
    (hIndep : IndepFun τ noise μ) (p_ij : ℝ)
    (hτ_law : μ.map τ =
      ENNReal.ofReal p_ij • Measure.dirac 1 + ENNReal.ofReal (1 - p_ij) • Measure.dirac 0)
    (α_ij σ_ij : ℝ) (x_i : EuclideanSpace ℝ (Fin d))
    (hnoise_law : μ.map noise = gaussianIso 0 σ_ij) :
    μ.map (fun ω ↦ τ ω • (α_ij • x_i + noise ω)) = localSignalLaw p_ij α_ij σ_ij x_i := by
  let g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ q.1 • (α_ij • x_i + q.2)
  have hg : Measurable g := by fun_prop
  have hprod_law : μ.map (fun ω ↦ (τ ω, noise ω)) = (μ.map τ).prod (μ.map noise) :=
    (indepFun_iff_map_prod_eq_prod_map_map hτ.aemeasurable hnoise.aemeasurable).mp hIndep
  have h1 : (gaussianIso 0 σ_ij).map (fun z ↦ α_ij • x_i + z) = gaussianIso (α_ij • x_i) σ_ij := by
    rw [gaussianIso_map_add_const, add_zero]
  have h0 : (gaussianIso 0 σ_ij).map (fun _ : EuclideanSpace ℝ (Fin d) ↦
      (0 : EuclideanSpace ℝ (Fin d))) = Measure.dirac 0 := by
    simp [Measure.map_const, measure_univ]
  have hcomp : (fun ω ↦ τ ω • (α_ij • x_i + noise ω)) = g ∘ fun ω ↦ (τ ω, noise ω) := rfl
  rw [hcomp, ← Measure.map_map hg (hτ.prodMk hnoise), hprod_law, hτ_law, hnoise_law]
  ext E hE
  rw [Measure.map_apply hg hE, Measure.prod_apply (hg hE)]
  simp only [smul_eq_mul, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  have hpre1 : Prod.mk (1 : ℝ) ⁻¹' (g ⁻¹' E) = (fun z ↦ α_ij • x_i + z) ⁻¹' E := by
    ext z; simp [g]
  have hpre0 : Prod.mk (0 : ℝ) ⁻¹' (g ⁻¹' E) =
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) ⁻¹' E := by
    ext z; simp [g]
  rw [hpre1, hpre0, ← Measure.map_apply (by fun_prop) hE, ← Measure.map_apply measurable_const hE,
    h1, h0]
  simp [localSignalLaw_apply, add_apply, smul_apply, smul_eq_mul]

/-- **Theorem 4.1 (`thm:local-privacy-node-node`)**: for $x_i, x_i' \in \mathbb{B}_d(R)$ ($R > 0$),
$p_{ij} \in [0, 1]$, $\alpha_{ij} \ge 0$, $\sigma_{ij} > 0$, and $\delta_{ij} \in (0, 1]$ in the
Gaussian-mechanism regime $\epsilon_{ij} \le 1$, the node-to-node signal distribution
`localSignalLaw p_ij α_ij σ_ij x_i` is $(\epsilon_{ij}, p_{ij}\delta_{ij})$-indistinguishable from
`localSignalLaw p_ij α_ij σ_ij x_i'`. -/
theorem isApproxIndistinguishable_localSignalLaw {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x_i x_i' : EuclideanSpace ℝ (Fin d)} (hx : ‖x_i‖ ≤ R) (hx' : ‖x_i'‖ ≤ R)
    {p_ij : ℝ} (hp0 : 0 ≤ p_ij) (hp1 : p_ij ≤ 1)
    {α_ij σ_ij δ_ij : ℝ} (hα : 0 ≤ α_ij) (hσ : 0 < σ_ij) (hδ0 : 0 < δ_ij) (hδ1 : δ_ij ≤ 1)
    (hε1 : localNodeEpsilon R p_ij α_ij σ_ij δ_ij ≤ 1) :
    IsApproxIndistinguishable (localNodeEpsilon R p_ij α_ij σ_ij δ_ij) (p_ij * δ_ij)
      (localSignalLaw p_ij α_ij σ_ij x_i) (localSignalLaw p_ij α_ij σ_ij x_i') := by
  have _ := isProbabilityMeasure_localSignalLaw hp0 hp1 α_ij σ_ij x_i
  have _ := isProbabilityMeasure_localSignalLaw hp0 hp1 α_ij σ_ij x_i'
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [localNodeEpsilon_apply, localSignalLaw_apply, isApproxIndistinguishable_refl]
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have heps0 : localNodeEpsilon R p_ij 0 σ_ij δ_ij = 0 := by
        simp [localNodeEpsilon_apply, hp_pos]
      rw [heps0, show localSignalLaw p_ij 0 σ_ij x_i' = localSignalLaw p_ij 0 σ_ij x_i by
        simp [localSignalLaw_apply]]
      exact isApproxIndistinguishable_refl _ le_rfl (mul_nonneg hp_pos.le hδ0.le)
    · have heps_eq : localNodeEpsilon R p_ij α_ij σ_ij δ_ij =
          Real.sqrt (2 * Real.log (1.25 / δ_ij)) * (2 * α_ij * R / σ_ij) :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos)
      have hlog_pos : 0 < 2 * Real.log (1.25 / δ_ij) := by
        have hgt1 : 1 < 1.25 / δ_ij := (one_lt_div hδ0).mpr (by linarith)
        exact mul_pos (by norm_num) (Real.log_pos hgt1)
      set κ : ℝ := Real.sqrt (2 * Real.log (1.25 / δ_ij))
      have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlog_pos
      have hκ_sq : 2 * Real.log (1.25 / δ_ij) ≤ κ ^ 2 := by
        simp only [κ, Real.sq_sqrt hlog_pos.le, le_rfl]
      set Δ : ℝ := 2 * α_ij * R
      have hΔ_pos : 0 < Δ := by positivity
      have heps_pos : 0 < localNodeEpsilon R p_ij α_ij σ_ij δ_ij := by
        rw [heps_eq]; exact mul_pos hκ_pos (div_pos hΔ_pos hσ)
      have hμ_bound : ‖α_ij • x_i - α_ij • x_i'‖ ≤ Δ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        have hdiff : ‖x_i - x_i'‖ ≤ 2 * R := by
          calc
            ‖x_i - x_i'‖ ≤ ‖x_i‖ + ‖x_i'‖ := norm_sub_le x_i x_i'
            _ ≤ R + R := add_le_add hx hx'
            _ = 2 * R := by ring
        calc
          α_ij * ‖x_i - x_i'‖ ≤ α_ij * (2 * R) := mul_le_mul_of_nonneg_left hdiff hα_pos.le
          _ = Δ := by simp only [Δ]; ring
      have hσ_ge : κ * Δ / localNodeEpsilon R p_ij α_ij σ_ij δ_ij ≤ σ_ij := by
        rw [heps_eq]
        have heq : κ * Δ / (κ * (Δ / σ_ij)) = σ_ij := by
          field_simp [hκ_pos.ne', hΔ_pos.ne', hσ.ne']
        exact le_of_eq heq
      have hgauss : IsApproxIndistinguishable (localNodeEpsilon R p_ij α_ij σ_ij δ_ij) δ_ij
          (gaussianIso (α_ij • x_i) σ_ij) (gaussianIso (α_ij • x_i') σ_ij) :=
        isApproxIndistinguishable_gaussianIso hμ_bound hΔ_pos heps_pos hε1 hδ0
          hκ_pos hκ_sq hσ_ge
      exact isApproxIndistinguishable_bernoulliMix rfl hp_pos.le hp1 heps_pos.le hgauss

/-! ### Bernstein concentration parameter
(`lem:bernstein_inequality`, `cor:choice_of_t_bernstein_inequality`) -/

/-- Repaired Bernstein concentration radius
$r = \frac{M/3 + \sqrt{M^2/9 + 2V / \log(2/\delta')}}{1 / \log(2/\delta')}$, the exact positive
root of $2 \exp(-r^2 / (2(V + Mr/3))) = \delta'$. -/
@[expose] noncomputable def bernsteinRadius (M V delta' : ℝ) : ℝ :=
  (M / 3 + Real.sqrt (M ^ 2 / 9 + 2 * V / Real.log (2 / delta'))) / (1 / Real.log (2 / delta'))

theorem bernsteinRadius_def :
    bernsteinRadius = fun M V delta' ↦
      (M / 3 + Real.sqrt (M ^ 2 / 9 + 2 * V / Real.log (2 / delta'))) /
        (1 / Real.log (2 / delta')) :=
  rfl

@[simp]
theorem bernsteinRadius_apply (M V delta' : ℝ) :
    bernsteinRadius M V delta' =
      (M / 3 + Real.sqrt (M ^ 2 / 9 + 2 * V / Real.log (2 / delta'))) /
        (1 / Real.log (2 / delta')) :=
  rfl

/-- Verbatim Bernstein radius expression from Equation (8) of `arXiv:2406.03766v1`, which omits
the factor of $2$ in the denominator of Bernstein's inequality (giving $\frac{\log(2/\delta')}{2}$
and $4V$ instead of $\log(2/\delta')$ and $2V$) and writes $M / 9$ instead of $M^2 / 9$ inside
the square root. -/
@[expose] noncomputable def bernsteinRadiusPaper (M V delta' : ℝ) : ℝ :=
  (M / 3 + Real.sqrt (M / 9 + 4 * V / Real.log (2 / delta'))) / (2 / Real.log (2 / delta'))

theorem bernsteinRadiusPaper_def :
    bernsteinRadiusPaper = fun M V delta' ↦
      (M / 3 + Real.sqrt (M / 9 + 4 * V / Real.log (2 / delta'))) /
        (2 / Real.log (2 / delta')) :=
  rfl

@[simp]
theorem bernsteinRadiusPaper_apply (M V delta' : ℝ) :
    bernsteinRadiusPaper M V delta' =
      (M / 3 + Real.sqrt (M / 9 + 4 * V / Real.log (2 / delta'))) /
        (2 / Real.log (2 / delta')) :=
  rfl

/-- Positivity of `bernsteinRadius M V delta'` when `0 < M`, `0 ≤ V`, and `delta' ∈ (0, 1]`. -/
theorem bernsteinRadius_pos {M V delta' : ℝ} (hM : 0 < M) (hV : 0 ≤ V)
    (hδ0 : 0 < delta') (hδ1 : delta' ≤ 1) :
    0 < bernsteinRadius M V delta' := by
  have hlog : 0 < Real.log (2 / delta') := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hrad : 0 ≤ M ^ 2 / 9 + 2 * V / Real.log (2 / delta') := by positivity
  rw [bernsteinRadius_apply]
  positivity

/-- Exact quadratic identity: for `0 < M`, `0 ≤ V`, and `delta' ∈ (0, 1]`,
`2 * Real.exp (-r^2 / (2 * (V + M * r / 3))) = delta'` at `r = bernsteinRadius M V delta'`. -/
theorem two_mul_exp_bernsteinRadius_eq {M V delta' : ℝ} (hM : 0 < M) (hV : 0 ≤ V)
    (hδ0 : 0 < delta') (hδ1 : delta' ≤ 1) :
    2 * Real.exp (-(bernsteinRadius M V delta') ^ 2 /
      (2 * (V + M * bernsteinRadius M V delta' / 3))) = delta' := by
  set L : ℝ := Real.log (2 / delta')
  have hL : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  set r : ℝ := bernsteinRadius M V delta'
  have hr : 0 < r := bernsteinRadius_pos hM hV hδ0 hδ1
  set D : ℝ := M ^ 2 / 9 + 2 * V / L
  have hD : 0 ≤ D := by simp only [D]; positivity
  have hr_eq : r = L * (M / 3 + Real.sqrt D) := by
    simp only [r, bernsteinRadius_apply, L, D]; field_simp [hL.ne']
  have hquad : r ^ 2 = 2 * L * (V + M * r / 3) := by
    rw [hr_eq]
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
    calc
      (L * (M / 3 + Real.sqrt D)) ^ 2
          = L ^ 2 * (M ^ 2 / 9 + (2 * M / 3) * Real.sqrt D + Real.sqrt D ^ 2) := by ring
      _ = L ^ 2 * (M ^ 2 / 9 + (2 * M / 3) * Real.sqrt D + D) := by rw [hsq]
      _ = 2 * L * (V + M * (L * (M / 3 + Real.sqrt D)) / 3) := by
            simp only [D]; field_simp [hL.ne']; ring
  have hden : 0 < 2 * (V + M * r / 3) := by positivity
  have hexp_arg : -r ^ 2 / (2 * (V + M * r / 3)) = -L := by
    rw [hquad]; field_simp [hden.ne']
  rw [hexp_arg]
  have hexpL : Real.exp (-L) = delta' / 2 := by
    dsimp only [L]
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
  rw [hexpL]; ring

/-- **Lemma 14.4 & Corollary 4.4**: for independent zero-mean centered link noise
contributions $X_k = (\tau_{kj} - p_{kj})\sigma_{kj}^2$ ($k \in [n]\setminus\{j\}$) with
$M \ge \max_{k \ne j} \sigma_{kj}^2 > 0$ and $V = \sum_{k \ne j} p_{kj}(1 - p_{kj})\sigma_{kj}^4$,
choosing `r ≥ bernsteinRadius M V delta'` ensures
$\Pr(|\zeta_j - \zeta_j^\circ| \ge r) \le \delta'$. -/
theorem bernstein_tail_bound_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (j : Fin n)
    (τ : Ω → Fin n → Fin n → ℝ) (p σ : Fin n → Fin n → ℝ)
    (hIndep : iIndepFun (fun k ω ↦ (τ ω k j - p k j) * σ k j ^ 2) μ)
    (hMeas : ∀ k ∈ Finset.univ.erase j,
      AEMeasurable (fun ω ↦ (τ ω k j - p k j) * σ k j ^ 2) μ)
    (hMean : ∀ k ∈ Finset.univ.erase j,
      μ[fun ω ↦ (τ ω k j - p k j) * σ k j ^ 2] = 0)
    (hBound01 : ∀ k ∈ Finset.univ.erase j, ∀ᵐ ω ∂μ, |τ ω k j - p k j| ≤ 1)
    (hVar : ∀ k ∈ Finset.univ.erase j,
      ∫ ω, ((τ ω k j - p k j) * σ k j ^ 2) ^ 2 ∂μ = p k j * (1 - p k j) * σ k j ^ 4)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ k ∈ Finset.univ.erase j, σ k j ^ 2 ≤ M)
    {delta' r : ℝ} (hδ0 : 0 < delta') (hδ1 : delta' ≤ 1)
    (hr : bernsteinRadius M
      (∑ k ∈ Finset.univ.erase j, p k j * (1 - p k j) * σ k j ^ 4) delta' ≤ r) :
    μ.real {ω | r ≤ |∑ k ∈ Finset.univ.erase j, (τ ω k j - p k j) * σ k j ^ 2|} ≤ delta' := by
  set S := Finset.univ.erase j
  set V := ∑ k ∈ S, p k j * (1 - p k j) * σ k j ^ 4
  have hV_nonneg : 0 ≤ V := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hnn : 0 ≤ ∫ ω, ((τ ω k j - p k j) * σ k j ^ 2) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hVar k hk] at hnn
    exact hnn
  set r₀ := bernsteinRadius M V delta'
  have hr₀_pos : 0 < r₀ := bernsteinRadius_pos hM_pos hV_nonneg hδ0 hδ1
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr
  have hmono_set :
      μ.real {ω | r ≤ |∑ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2|} ≤
        μ.real {ω | r₀ ≤ |∑ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2|} :=
    measureReal_mono fun _ hω ↦ le_trans hr hω
  have hb_ae : ∀ k ∈ S, ∀ᵐ ω ∂μ, |(τ ω k j - p k j) * σ k j ^ 2| ≤ M := by
    intro k hk
    filter_upwards [hBound01 k hk] with ω hω
    rw [abs_mul, abs_of_nonneg (sq_nonneg (σ k j))]
    calc
      |τ ω k j - p k j| * σ k j ^ 2 ≤ 1 * σ k j ^ 2 :=
        mul_le_mul_of_nonneg_right hω (sq_nonneg _)
      _ = σ k j ^ 2 := one_mul _
      _ ≤ M := hM k hk
  have hv_eq : ∑ k ∈ S, ∫ ω, ((τ ω k j - p k j) * σ k j ^ 2) ^ 2 ∂μ = V :=
    Finset.sum_congr rfl hVar
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
  · have hsum_ae : ∀ᵐ ω ∂μ, ∑ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2 = 0 := by
      have hall : ∀ k ∈ S, ∀ᵐ ω ∂μ, (τ ω k j - p k j) * σ k j ^ 2 = 0 := by
        intro k hk
        have hterm_nn : ∀ i ∈ S, 0 ≤ p i j * (1 - p i j) * σ i j ^ 4 := by
          intro i hi
          have hnn : 0 ≤ ∫ ω, ((τ ω i j - p i j) * σ i j ^ 2) ^ 2 ∂μ :=
            integral_nonneg fun _ ↦ sq_nonneg _
          rwa [hVar i hi] at hnn
        have hk0 : p k j * (1 - p k j) * σ k j ^ 4 = 0 := by
          have hle := Finset.single_le_sum hterm_nn hk
          exact le_antisymm (hV0 ▸ hle) (hterm_nn k hk)
        have hint0 : ∫ ω, ((τ ω k j - p k j) * σ k j ^ 2) ^ 2 ∂μ = 0 := by rw [hVar k hk, hk0]
        have hIntSq : Integrable (fun ω ↦ ((τ ω k j - p k j) * σ k j ^ 2) ^ 2) μ := by
          refine Integrable.mono' (integrable_const (M ^ 2))
            ((hMeas k hk).aestronglyMeasurable.pow 2) ?_
          filter_upwards [hb_ae k hk] with ω hω
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2
        have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hIntSq).mp hint0
        filter_upwards [hae_sq] with ω hω
        exact sq_eq_zero_iff.mp hω
      have hfin : ∀ᵐ ω ∂μ, ∀ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2 = 0 :=
        (ae_ball_iff (Finset.countable_toSet S)).mpr hall
      filter_upwards [hfin] with ω hω
      exact Finset.sum_eq_zero hω
    have hnull : μ.real {ω | r ≤ |∑ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2|} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null
        (fun ω (hω : r ≤ |∑ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2|) ↦ ?_) hsum_ae
      intro heq
      change ∑ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2 = 0 at heq
      rw [heq, abs_zero] at hω
      linarith
    linarith
  · have hv_sum_pos : 0 < ∑ k ∈ S, ∫ ω, ((τ ω k j - p k j) * σ k j ^ 2) ^ 2 ∂μ := by
      rw [hv_eq]; exact hV_pos
    have hbennett := hIndep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      hMeas hMean hb_ae hM_pos hv_sum_pos hr₀_pos.le
    rw [hv_eq] at hbennett
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein hM_pos hV_pos hr₀_pos.le
    calc
      μ.real {ω | r ≤ |∑ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2|}
          ≤ μ.real {ω | r₀ ≤ |∑ k ∈ S, (τ ω k j - p k j) * σ k j ^ 2|} := hmono_set
      _ ≤ 2 * Real.exp (-(V / M ^ 2) * bennettRate (M * r₀ / V)) := hbennett
      _ ≤ 2 * Real.exp (-r₀ ^ 2 / (2 * (V + M * r₀ / 3))) :=
            mul_le_mul_of_nonneg_left hbern (by norm_num)
      _ = delta' := two_mul_exp_bernsteinRadius_eq hM_pos hV_nonneg hδ0 hδ1

/-- Counterexample showing that the literal expression `bernsteinRadiusPaper` from Equation (8)
(which omits the factor of $2$ in the denominator of Bernstein's inequality and writes $M / 9$
instead of $M^2 / 9$ inside the square root) fails to satisfy the Bernstein quadratic tail
equation $2 \exp(-r^2 / (2(V + Mr/3))) \le \delta'$ at $M = 9, V = 0, \delta' = 2e^{-1}$. -/
theorem bernsteinRadiusPaper_quad_counterexample :
    let M : ℝ := 9
    let V : ℝ := 0
    let delta' : ℝ := 2 * Real.exp (-1)
    0 < delta' ∧ delta' < 1 ∧
    bernsteinRadiusPaper M V delta' = 2 ∧
    bernsteinRadius M V delta' = 6 ∧
    delta' < 2 * Real.exp (-(bernsteinRadiusPaper M V delta') ^ 2 /
      (2 * (V + M * bernsteinRadiusPaper M V delta' / 3))) ∧
    2 * Real.exp (-(bernsteinRadius M V delta') ^ 2 /
      (2 * (V + M * bernsteinRadius M V delta' / 3))) = delta' := by
  intro M V delta'
  have hδ0 : 0 < delta' := by simp only [delta']; positivity
  have hδ1 : delta' < 1 := by
    simp only [delta']
    have he1 : Real.exp 1 > 2 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hlog : Real.log (2 / delta') = 1 := by
    simp only [delta']
    have hdiv : 2 / (2 * Real.exp (-1)) = Real.exp 1 := by rw [Real.exp_neg]; field_simp
    rw [hdiv, Real.log_exp]
  have hp : bernsteinRadiusPaper M V delta' = 2 := by
    simp only [bernsteinRadiusPaper_apply, M, V, hlog]
    norm_num
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr : bernsteinRadius M V delta' = 6 := by
    simp only [bernsteinRadius_apply, M, V, hlog]
    norm_num [h9]
  refine ⟨hδ0, hδ1, hp, hr, ?_, two_mul_exp_bernsteinRadius_eq (by norm_num) le_rfl hδ0 hδ1.le⟩
  rw [hp]
  simp only [M, V, delta']
  have hexp_lt : Real.exp (-1 : ℝ) < Real.exp (-(2 : ℝ) ^ 2 / (2 * (0 + 9 * 2 / 3))) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

end Papers.arxiv_2406_03766
